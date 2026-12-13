import FormalDerivativeRiemann.DedekindSplitPrimeInterval

/-! A full family of degree-one reductions accounts for the entire local
degree sum. The field stays fixed while the real scale tends to infinity. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Ideal Finset Filter
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem all_local_degrees_one {p : ℕ} (hp : p.Prime)
    (hfull : linearMultiplicity K p = Module.finrank ℚ K)
    (Q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :
    Q.val.ramificationIdx ℤ = 1 ∧ Q.val.inertiaDeg ℤ = 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let I := Ideal.span {(p : ℤ)}
  have hI : I.IsPrime := inferInstance
  let _ := Fintype.ofFinite (I.primesOver (𝓞 K))
  let e : ↥(linearPrimes K p) → I.primesOver (𝓞 K) := fun P =>
    ⟨P.val.val, isPrime_of_prime P.val.property, by
      have hAbove (v : PrimeIdeal K) (hv : rationalBase v = p) : v.val.LiesOver I := by
        unfold I
        rw [← hv]
        exact Int.liesOver_span_absNorm _
      exact hAbove P.val ((mem_linearPrimes K p P.val).mp P.property).2⟩
  have hi : Function.Injective e := fun _ _ h =>
    Subtype.ext (Subtype.ext (congrArg (fun v : I.primesOver (𝓞 K) => v.val) h))
  have hc : Module.finrank ℚ K ≤ Fintype.card (I.primesOver (𝓞 K)) := by
    rw [← hfull, linearMultiplicity, ← Fintype.card_coe]
    exact Fintype.card_le_of_injective e hi
  let wt (v : I.primesOver (𝓞 K)) := v.val.ramificationIdx ℤ * v.val.inertiaDeg ℤ
  have hsum : ∑ v, wt v = Module.finrank ℚ K := by
    rw [← RingOfIntegers.rank K]
    exact Ideal.sum_ramification_inertia_eq_finrank I (𝓞 K)
  have hpos (v : I.primesOver (𝓞 K)) : 1 ≤ wt v :=
    Nat.mul_pos (v.val.ramificationIdx_pos ℤ) (v.val.inertiaDeg_pos ℤ)
  have hle : wt Q ≤ 1 := by
    by_contra! ht
    have bad : (∑ _v : I.primesOver (𝓞 K), (1 : ℕ)) < ∑ v, wt v :=
      sum_lt_sum (fun v _ => hpos v) ⟨Q,mem_univ _,ht⟩
    rw [hsum, sum_const, card_univ, smul_eq_mul, mul_one] at bad
    exact bad.not_ge hc
  have he := Q.val.ramificationIdx_pos ℤ
  have hf := Q.val.inertiaDeg_pos ℤ
  exact ⟨((Nat.le_mul_of_pos_right _ hf).trans hle).antisymm he,
    ((Nat.le_mul_of_pos_left _ he).trans hle).antisymm hf⟩

/-- Choose the prime on the logarithmic scale. Taking the floor leaves
no rounding error on the upper side, and p is strictly larger than it. -/
theorem auxiliary_split_scale :
    ∀ᶠ m : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ m^2 ≤ Real.log p ∧ Real.log p ≤ 2*m^2 ∧
      ∀ Q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
        Q.val.ramificationIdx ℤ = 1 ∧ Q.val.inertiaDeg ℤ = 1 := by
  have hm : Tendsto (fun m : ℝ => m^2) atTop atTop := tendsto_pow_atTop (by decide)
  have hn : Tendsto (fun m : ℝ => ⌊Real.exp (m^2)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (Real.tendsto_exp_atTop.comp hm)
  filter_upwards [hn.eventually (full_reductions_dyadic K),
    hm.eventually (eventually_ge_atTop (Real.log 2))] with m h hlog
  obtain ⟨p,hp,hlo,hhi,hfull,_⟩ := h
  have hpp : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  refine ⟨p,hp,?_,?_,all_local_degrees_one K hp hfull⟩
  · exact (Real.le_log_iff_exp_le hpp).mpr ((Nat.floor_lt (Real.exp_pos _).le).mp hlo).le
  · apply (Real.log_le_iff_le_exp hpp).mpr
    rw [two_mul, Real.exp_add]
    have h2 : 2 ≤ Real.exp (m^2) := (Real.log_le_iff_le_exp (by norm_num)).mp hlog
    exact (show (p : ℝ) ≤ 2 * (⌊Real.exp (m^2)⌋₊ : ℝ) by exact_mod_cast hhi).trans
      (mul_le_mul h2 (Nat.floor_le (Real.exp_pos _).le) (Nat.cast_nonneg _) (Real.exp_pos _).le)

end FormalDerivativeRiemann.Dedekind
