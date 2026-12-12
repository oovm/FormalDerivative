import FormalDerivativeSzpiro.FieldCastNorm

/-! A primitive signed difference at a prime of an arbitrary number field. -/
namespace FormalDerivative.Szpiro.FieldProfile
open IsDedekindDomain NumberField
open scoped Classical WithZero
variable {K : Type*} [Field K] [NumberField K]

theorem ord_abs (P : Place K) (a : ℤ) :
    ord P (a:K) = ord P (a.natAbs:K) := by
  rcases le_total 0 a with h|h
  · rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg h]
  · rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonpos h,Int.cast_neg]
    simp [ord]

theorem cast_mem (P : Place K) {n : ℕ} (hn : n ≠ 0) :
    0 < ord P (n:K) ↔ (n:𝓞 K) ∈ P.asIdeal := by
  rw [ord,← map_natCast (algebraMap (𝓞 K) K) n,P.valuation_of_algebraMap,
    ← P.intValuation_lt_one_iff_mem, P.intValuation_if_neg (by exact_mod_cast hn : (n:𝓞 K) ≠ 0),
    WithZero.log_exp,WithZero.exp_lt_one_iff]
  omega

theorem cast_coprime (P : Place K) {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : IsCoprime a b) :
    ord P (a.natAbs:K) = 0 ∨ ord P (b.natAbs:K) = 0 := by
  have h₁ := Int.natAbs_ne_zero.mpr ha
  have h₂ := Int.natAbs_ne_zero.mpr hb
  by_contra! h
  have hm := (cast_mem P h₁).mp (lt_of_le_of_ne (cast_nonneg P h₁) h.1.symm)
  have hn := (cast_mem P h₂).mp (lt_of_le_of_ne (cast_nonneg P h₂) h.2.symm)
  have ia (x : ℤ) (hx : (x.natAbs : 𝓞 K) ∈ P.asIdeal) : (x : 𝓞 K) ∈ P.asIdeal := by
    rw [← Int.cast_natCast, Int.natCast_natAbs] at hx
    rcases le_total 0 x with h|h
    · rwa [abs_of_nonneg h] at hx
    · rwa [abs_of_nonpos h,Int.cast_neg,Ideal.neg_mem_iff] at hx
  obtain ⟨u,v,huv⟩ := hc
  have he := congrArg (Int.castRingHom (𝓞 K)) huv
  simp only [map_add,map_mul,map_one,Int.coe_castRingHom] at he
  exact P.isPrime.one_notMem (he ▸ P.asIdeal.add_mem
    (P.asIdeal.mul_mem_left (u:𝓞 K) (ia a hm)) (P.asIdeal.mul_mem_left (v:𝓞 K) (ia b hn)))

theorem cast_radical (P : Place K) {c : ℤ} (hc : c ≠ 0)
    (h : ord P (c.natAbs:K) ≠ 0) : 0 < ord P (absRad c:K) := by
  have hn := Int.natAbs_ne_zero.mpr hc
  have hm := (cast_mem P hn).mp (lt_of_le_of_ne (cast_nonneg P hn) h.symm)
  have hd : (c.natAbs : 𝓞 K) ∣ (absRad c : 𝓞 K)^c.natAbs := by
    rw [← Nat.cast_pow]
    exact Nat.cast_dvd_cast (Nat.dvd_prod_primeFactors_pow_self hn)
  exact (cast_mem P (absRad_pos c).ne').mpr
    (P.isPrime.mem_of_pow_mem _ (P.asIdeal.mem_of_dvd hd hm))

noncomputable def castRatio (K : Type*) [Field K] (T : PrimitiveDifference) : K :=
  (T.A:K) / T.C

theorem cast_ne (K : Type*) [Field K] [NumberField K] (T : PrimitiveDifference) :
    castRatio K T ≠ 0 ∧ castRatio K T ≠ 1 := by
  have hc : (T.C:K) ≠ 0 := by exact_mod_cast T.hc
  refine ⟨div_ne_zero (by exact_mod_cast T.ha) hc,fun h => ?_⟩
  have he : T.A = T.C := by exact_mod_cast (div_eq_one_iff_eq hc).mp h
  have hr := T.rel
  exact T.hb (by omega)

/-- Both the pole and the shift are read from the same signed relation. -/
theorem cast_data (P : Place K) (T : PrimitiveDifference) :
    let a := ord P (T.A.natAbs:K)
    let b := ord P (T.B.natAbs:K)
    let c := ord P (T.C.natAbs:K)
    primitiveOrders a b c ∧ pole P (castRatio K T) = c ∧
      raw P (castRatio K T) = min (3*(a-b)) (2*(a-b)) := by
  have ha : (T.A:K) ≠ 0 := by exact_mod_cast T.ha
  have hb : (T.B:K) ≠ 0 := by exact_mod_cast T.hb
  have hc : (T.C:K) ≠ 0 := by exact_mod_cast T.hc
  have hr : (T.A:K) - T.B = T.C := by exact_mod_cast T.rel
  have hpr : primitiveOrders (ord P (T.A.natAbs:K)) (ord P (T.B.natAbs:K))
      (ord P (T.C.natAbs:K)) := by
    obtain ⟨u,v,huv⟩ := T.cop
    refine ⟨cast_nonneg P (Int.natAbs_ne_zero.mpr T.ha),
      cast_nonneg P (Int.natAbs_ne_zero.mpr T.hb),cast_nonneg P (Int.natAbs_ne_zero.mpr T.hc),
      cast_coprime P T.ha T.hb T.cop,cast_coprime P T.ha T.hc ?_,cast_coprime P T.hb T.hc ?_⟩
    · exact ⟨u+v,-v,by rw [← T.rel]; linear_combination huv⟩
    · exact ⟨u+v,u,by rw [← T.rel]; linear_combination huv⟩
  obtain ⟨hz,hz'⟩ := cast_ne K T
  have hz₁ := congrArg (ord P) (div_mul_cancel₀ (T.A:K) hc)
  change ord P (castRatio K T * (T.C:K)) = _ at hz₁
  rw [ord_mul P hz hc,ord_abs P T.C,ord_abs P T.A] at hz₁
  have hbase : base (castRatio K T) * T.B = (T.A:K) := by
    rw [base,div_mul_eq_mul_div,div_eq_iff (sub_ne_zero.mpr hz'),castRatio]
    rw [show (T.B:K) = (T.A:K) - T.C by linear_combination -hr]
    field_simp
  have htt : base (castRatio K T) ≠ 0 := div_ne_zero hz (sub_ne_zero.mpr hz')
  have hz₂ := congrArg (ord P) hbase
  rw [ord_mul P htt hb,ord_abs P T.B,ord_abs P T.A] at hz₂
  refine ⟨hpr,?_,?_⟩
  · unfold pole
    unfold primitiveOrders at hpr
    omega
  · unfold raw common
    rw [show ord P (base (castRatio K T)) =
      ord P (T.A.natAbs:K) - ord P (T.B.natAbs:K) by omega]

end FormalDerivative.Szpiro.FieldProfile
