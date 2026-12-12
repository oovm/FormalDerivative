import FormalDerivativeRiemann.DedekindPrimeSplit

/-!
# 右侧零点迫使素理想本身的加权计数越界
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex Asymptotics Filter Finset
set_option autoImplicit false
set_option maxHeartbeats 850000

variable (K : Type*) [Field K] [NumberField K]

noncomputable def thetaError (n : ℕ) : ℂ :=
  (∑ j ∈ Icc 1 n, primeNormWeight K j) - (n : ℂ)

noncomputable def higherSum (n : ℕ) : ℂ := ∑ j ∈ Icc 1 n, higherWeight K j

theorem primeError_split (n : ℕ) : primeError K n = thetaError K n + higherSum K n := by
  rw [primeError_eq, thetaError, higherSum]
  simp_rw [normMangoldt_split K]
  rw [sum_add_distrib]
  ring

theorem higherSum_isBigO {a : ℝ} (ha : 1/2 < a) :
    higherSum K =O[atTop] fun n : ℕ => (n : ℝ)^a := by
  have hs : Summable (fun j => ‖LSeries.term (higherWeight K) (a : ℂ) j‖) :=
    (higherWeight_summable K (s := a) ha).norm
  refine Asymptotics.IsBigO.of_bound (∑' j, ‖LSeries.term (higherWeight K) (a : ℂ) j‖) ?_
  refine Eventually.of_forall fun n => ?_
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ)^a)]
  have hp : 0 ≤ a := by linarith
  refine (norm_sum_le (Icc 1 n) (higherWeight K)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (hs.sum_le_tsum (Icc 1 n) (fun _ _ => norm_nonneg _)) (by positivity : 0 ≤ (n : ℝ)^a))
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro j hj
  obtain ⟨hj₀,hjn⟩ := mem_Icc.mp hj
  have hj' : 0 < j := hj₀
  rw [LSeries.term_of_ne_zero hj'.ne', norm_div, Complex.norm_natCast_cpow_of_pos hj', ofReal_re]
  have hpos : 0 < (j : ℝ)^a := by positivity
  exact le_trans (div_mul_cancel₀ ‖higherWeight K j‖ hpos.ne').symm.le
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hjn) hp)
      (div_nonneg (norm_nonneg _) hpos.le))

theorem thetaError_not_isBigO {ρ : ℂ} (hz : continuedZeta K ρ = 0) (hlt : ρ.re < 1)
    {a : ℝ} (ha : 1/2 < a) (hρ : a < ρ.re) :
    ¬ (thetaError K =O[atTop] fun n => (n : ℝ)^a) := by
  intro h
  apply primeError_not_isBigO K hz hlt (by linarith : 0 ≤ a) hρ
  exact (h.add (higherSum_isBigO K ha)).congr_left fun n => (primeError_split K n).symm

theorem thetaError_exceeds {ρ : ℂ} (hz : continuedZeta K ρ = 0) (hlt : ρ.re < 1)
    {a : ℝ} (ha : 1/2 < a) (hρ : a < ρ.re) (C : ℝ) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ C * (n : ℝ)^a < ‖(∑ j ∈ Icc 1 n, primeNormWeight K j) - (n : ℂ)‖ := by
  by_contra! h
  apply thetaError_not_isBigO K hz hlt ha hρ
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ)^a)]
  exact h n hn

theorem thetaError_right_half_exclusion
    (h : ∀ a : ℝ, 1/2 < a → thetaError K =O[atTop] fun n => (n : ℝ)^a)
    {ρ : ℂ} (hr : 1/2 < ρ.re) (hne : ρ ≠ 1) : continuedZeta K ρ ≠ 0 := by
  apply primeError_right_half_exclusion K _ hr hne
  intro a ha
  exact ((h a ha).add (higherSum_isBigO K ha)).congr_left fun n => (primeError_split K n).symm

end FormalDerivativeRiemann.Dedekind
