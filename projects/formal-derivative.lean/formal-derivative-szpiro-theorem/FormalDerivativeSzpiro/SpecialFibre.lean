import FormalDerivativeSzpiro.IntegerExcess

/-! Special j-invariants and the full rational reduction with tame weights. -/
namespace FormalDerivative.Szpiro
open WeierstrassCurve IsDedekindDomain.HeightOneSpectrum
open scoped WithZero Classical

section Local
variable {A K : Type*} [CommRing A] [IsDedekindDomain A] [Field K] [CharZero K]
  [Algebra A K] [IsFractionRing A K] (E : WeierstrassCurve K) [E.IsElliptic]

private theorem short_special (hj : E.j / 1728 = 0 ∨ E.j / 1728 = 1) :
    ∃ (C : VariableChange K) (u v : K), C • E = mordellModel u v ∧
      u^3 - v^2 ≠ 0 ∧ (u = 0 ∨ v = 0) := by
  obtain ⟨C,u,v,he⟩ := short_equation E (by norm_num)
  have hn := (C • E).isUnit_Δ.ne_zero
  rw [he, mordellModel_discriminant] at hn
  have hw := right_ne_zero_of_mul hn
  have ht : (C • E).j = E.j := by rw [variableChange_j]
  have hz : E.j / 1728 = u^3 / (u^3-v^2) := by
    rw [← ht, j_eq, he, mordellModel_discriminant, mordellModel_c₄]
    field_simp
    ring
  refine ⟨C,u,v,he,hw,?_⟩
  rw [hz] at hj
  rcases hj with h | h
  · exact Or.inl (by simpa [hw] using h)
  · have h' := (div_eq_one_iff_eq hw).mp h
    exact Or.inr (by simpa using (show v^2 = 0 by linear_combination h'))

/-- One integral equation with small discriminant suffices for the upper bound. -/
theorem special_disc_bound_at (hj : E.j / 1728 = 0 ∨ E.j / 1728 = 1) (P : IsDedekindDomain.HeightOneSpectrum A) :
    (minDiscOrd P E : ℤ) ≤ 3 * (-WithZero.log (P.valuation K 12)) + 11 := by
  obtain ⟨C,u,v,he,hw,hzero⟩ := short_special E hj
  let V := P.valuation K
  let w := u^3 - v^2
  let c := -WithZero.log (V w)
  let q := c/12
  obtain ⟨s,hs⟩ := valuation_surjective K P (WithZero.exp q)
  have hs0 : s ≠ 0 := (Valuation.ne_zero_iff V).mp (hs ▸ WithZero.exp_ne_zero)
  let U := s^4*u
  let B := s^6*v
  have hscaled : V (U^3-B^2) = WithZero.exp (-(c-12*q)) := by
    have h : V w = WithZero.exp (-c) := by
      unfold c
      rw [neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff V).mpr hw)]
    rw [show U^3-B^2 = s^12*w by unfold U B w; ring, map_mul, map_pow, hs, h,
      ← WithZero.exp_nsmul, ← WithZero.exp_add, nsmul_eq_mul]
    congr 1
    push_cast
    ring
  have hle : V (U^3-B^2) ≤ 1 := by
    rw [hscaled, WithZero.exp_le_one_iff]
    unfold q
    omega
  have hi : V U ≤ 1 ∧ V B ≤ 1 := by
    rcases hzero with h | h
    · have hu : U = 0 := by simp [U,h]
      rw [hu, zero_pow (by decide : 3 ≠ 0), zero_sub, V.map_neg, map_pow] at hle
      exact ⟨by simp [hu], (pow_le_one_iff_of_nonneg zero_le (by decide : (2:ℕ) ≠ 0)).mp hle⟩
    · have hb : B = 0 := by simp [B,h]
      rw [hb, zero_pow (by decide : 2 ≠ 0), sub_zero, map_pow] at hle
      exact ⟨(pow_le_one_iff_of_nonneg zero_le (by decide : (3:ℕ) ≠ 0)).mp hle, by simp [hb]⟩
  let S := V.valuationSubring
  have hm : IsModelAt P E (mordellModel U B) := by
    constructor
    · let T : VariableChange K := ⟨(Units.mk0 s hs0)⁻¹,0,0,0⟩
      refine ⟨T*C,?_⟩
      rw [mul_smul, he]
      simp only [T,scale_mordell,inv_inv,Units.val_mk0,U,B]
    · apply (integralAt_iff P _).mpr
      refine ⟨mordellModel (⟨U,hi.1⟩ : S) (⟨B,hi.2⟩ : S),?_⟩
      ext <;> simp [mordellModel,baseChange]
      · exact Or.inl (map_ofNat (algebraMap S K) 3).symm
      · exact Or.inl (map_ofNat (algebraMap S K) 2).symm
  have h12 : V 12 = WithZero.exp (-(-WithZero.log (P.valuation K 12))) := by
    rw [neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff V).mpr (by norm_num : (12:K) ≠ 0))]
  let n := (3 * (-WithZero.log (P.valuation K 12)) + 11).toNat
  have hn : minDiscOrd P E ≤ n := by
    apply Nat.sInf_le
    refine ⟨_,hm,?_⟩
    rw [DivAt,mordellModel_discriminant,map_mul,map_pow,h12,hscaled,
      ← WithZero.exp_nsmul,← WithZero.exp_add,nsmul_eq_mul,WithZero.exp_le_exp]
    unfold n q
    omega
  have hpos : 0 ≤ (-WithZero.log (P.valuation K 12)) := by
    have hle : V 12 ≤ 1 := by simpa only [map_ofNat] using valuation_le_one (K := K) P 12
    rw [h12, WithZero.exp_le_one_iff] at hle
    omega
  change (minDiscOrd P E : ℤ) ≤ _
  unfold n at hn
  omega

theorem special_no_mult_at (hj : E.j / 1728 = 0 ∨ E.j / 1728 = 1) (P : IsDedekindDomain.HeightOneSpectrum A) :
    condExp P E ≠ 1 := by
  let V := P.valuation K
  have hjv : V E.j ≤ 1 := by
    rcases hj with h | h
    · have he : E.j = 0 := by simpa [show (1728 : K) ≠ 0 by norm_num] using h
      simp [he]
    · rw [(div_eq_one_iff_eq (by norm_num : (1728:K) ≠ 0)).mp h]
      simpa only [map_ofNat] using valuation_le_one (K := K) P 1728
  intro h
  obtain ⟨C,_,_,_,hm,_⟩ := realized_local_data P E
  have hmult := hm.mp (by exact_mod_cast h)
  have hd := hmult.badReduction
  have hc := hmult.multiplicativeReduction
  rw [place_dvr_valuation] at hd hc
  have hid : (C • E).c₄^3 = E.j * (C • E).Δ := by
    have he : (C • E).j = E.j := by rw [variableChange_j]
    rw [← he,j_eq]
    field_simp [(C • E).isUnit_Δ.ne_zero]
  have hval := congrArg V hid
  rw [map_pow,hc,one_pow,map_mul] at hval
  exact (not_lt.mpr hval.le) ((mul_le_of_le_one_left zero_le hjv).trans_lt hd)

end Local

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

theorem special_disc_bound (hj : E.j / 1728 = 0 ∨ E.j / 1728 = 1) (p : Nat.Primes) :
    (minDiscOrd (qPlace p) E : ℤ) ≤ 3 * intOrder p 12 + 11 := by
  have h := special_disc_bound_at E hj (qPlace p)
  have h12 := rational_valuation_int p.property (show (12 : ℤ) ≠ 0 by decide)
  rw [Int.cast_ofNat] at h12
  rwa [qPlace, h12, WithZero.log_exp, neg_neg] at h

theorem special_excess_bound (hj : E.j / 1728 = 0 ∨ E.j / 1728 = 1)
    (L : ℝ) (hL : 6 ≤ L) :
    totalExcess L E ≤ ∑ᶠ p, exceptionalCost L p := by
  apply finsum_le_finsum (excess_finite L E) (cost_finite L)
  intro p
  have hd := special_disc_bound E hj p
  have hl : 0 ≤ L := by linarith
  by_cases h5 : 5 ≤ (p : ℕ)
  · have h0 : intOrder p 12 = 0 := by
      have h := rational_valuation_int p.property (show (12:ℤ) ≠ 0 by decide)
      rw [Int.cast_ofNat, rational_twelve_unit p.property h5, eq_comm, WithZero.exp_eq_one] at h
      omega
    have htw := condExp_le_two (qPlace p) E
    have hn := special_no_mult_at E hj (qPlace p)
    have he := condExp_eq_zero_iff (qPlace p) E
    have h6 : (minDiscOrd (qPlace p) E : ℝ) ≤ 6 * condExp (qPlace p) E := by
      exact_mod_cast (show minDiscOrd (qPlace p) E ≤ 6 * condExp (qPlace p) E by omega)
    exact (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (h6.trans (mul_le_mul_of_nonneg_right hL (by positivity))))
      (log_prime_nonneg p)).trans (cost_nonneg L hL p)
  · have hm : intOrder p 12 ≤ 2 := by
      have h12 := rational_valuation_int p.property (show (12 : ℤ) ≠ 0 by decide)
      have h := twelve_bound p
      rw [Int.cast_ofNat] at h12
      rwa [qPlace, h12, WithZero.log_exp, neg_neg] at h
    have hd' : (minDiscOrd (qPlace p) E : ℝ) ≤ 17 := by
      exact_mod_cast (show minDiscOrd (qPlace p) E ≤ 17 by omega)
    rw [primeExcess,exceptionalCost,ite_eq_left (small_mem p h5)]
    have hp : 0 ≤ L * (condExp (qPlace p) E : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_right (by linarith) (log_prime_nonneg p)

/-- For every fixed slope, including 6, uniform boundedness on all rational
elliptic curves is equivalent to the signed integer profile inequality. -/
theorem rational_tame_iff_integer (L : ℝ) (hL : 6 ≤ L) :
    (∃ B : ℝ, ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic], totalExcess L W ≤ B) ↔
      (∃ B : ℝ, ∀ T : PrimitiveDifference, T.excess L ≤ B) := by
  rw [← nonspecial_excess_iff L hL]
  constructor
  · rintro ⟨B,h⟩
    exact ⟨B,fun W _ _ _ => h W⟩
  · rintro ⟨B,h⟩
    refine ⟨max B (∑ᶠ p, exceptionalCost L p),?_⟩
    intro W hW
    by_cases hj : W.j / 1728 = 0 ∨ W.j / 1728 = 1
    · exact (special_excess_bound W hj L hL).trans (le_max_right _ _)
    · push Not at hj
      exact (h W hj.1 hj.2).trans (le_max_left _ _)

end FormalDerivative.Szpiro
