import FormalDerivativeRiemann.DedekindSampleCap
import FormalDerivativeRiemann.DedekindWeightedExtra
import FormalDerivativeRiemann.DedekindExtraBudget

/-!
# 原区间中全重数读数相对首次整除读数的指数误差
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Polynomial Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable def valuationWindow (P : ℤ[X]) (c : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ range (sampleLength c n),
    valuationHit (momentWindow c n) (sampleWeight c n) (P.eval (k:ℤ))

theorem sampleWeight_nonneg (c : ℝ) (n : ℕ) {p : ℕ} (hp : p.Prime) :
    0 ≤ sampleWeight c n p := by
  have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_le)
  unfold sampleWeight
  positivity

theorem valueWindow_le_valuationWindow (P : ℤ[X]) (c : ℝ) (n : ℕ) :
    valueWindow P c n ≤ valuationWindow P c n := by
  rw [valuationWindow,← valueWindow_exact]
  apply le_add_of_nonneg_right
  refine sum_nonneg fun k _ => ?_
  rw [extraHit_as_sum]
  exact sum_nonneg fun p hp => mul_nonneg (by positivity)
    (sampleWeight_nonneg c n (mem_filter.mp hp).2)

theorem valueBase_pow_le {c : ℝ} (hc : 4 < c) {n p : ℕ} (hp : p ∈ momentWindow c n) :
    valueBase c ^ n ≤ (p:ℝ) := by
  obtain ⟨h₁,h₂,_⟩ := (mem_momentWindow hc n p).mp hp
  rw [valueBase,← Real.exp_nat_mul,← Real.le_log_iff_exp_le (Nat.cast_pos.mpr h₁),
    ← mul_div_assoc,div_le_iff₀ (by linarith : 0 < c+2),mul_comm (Real.log p)]
  exact h₂

theorem valuationWindow_error {P : ℤ[X]} (hm : P.Monic) (hi : Irreducible P)
    {c : ℕ} (hc : 6 ≤ c) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n : ℕ in atTop,
      valuationWindow P c n - valueWindow P c n ≤
        A / valueBase c ^ n * valueWindow P c n := by
  obtain ⟨D,hd⟩ := exists_sample_valuation_cap P c hc
  obtain ⟨m,hms⟩ := eventually_atTop.1 (eventually_simpleValuePrime hm hi)
  have hc' : (4:ℝ) < c := by exact_mod_cast (by omega : 4 < c)
  have hb : 1 < valueBase c := Real.one_lt_exp_iff.mpr
    (div_pos (Real.log_pos (by norm_num)) (by positivity))
  refine ⟨4 * (D:ℝ),by positivity,?_⟩
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hb).eventually
    (eventually_ge_atTop (m:ℝ))] with n hn
  have he := weighted_extra_le P (momentWindow c n) (sampleLength c n) D (sampleWeight c n)
    (R := valueBase c ^ n) (by
      intro p hp h
      have hu := valueBase_pow_le hc' hp
      exact ⟨hu,sampleWeight_nonneg _ _ h,hms p (by exact_mod_cast hn.trans hu),
        (sampleLength_bounds hc h hp).1,fun k hk => hd n p k h hp hk⟩)
  rw [← valueWindow_eq_blockHit] at he
  have hb' : 0 < valueBase c := Real.exp_pos _
  rw [valuationWindow,← valueWindow_exact,add_sub_cancel_left,div_mul_eq_mul_div,
    le_div_iff₀ (by positivity),mul_comm _ (valueBase c ^ n)]
  exact he

end FormalDerivativeRiemann.Dedekind
