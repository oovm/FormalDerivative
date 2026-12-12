import FormalDerivativeRiemann.DedekindPrimeCut

/-!
# 剩余次数大于一的素理想只贡献平方根量级
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Ideal Finset Asymptotics Filter
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable (K : Type*) [Field K] [NumberField K]

theorem higherDegreeMass_nonneg (n : ℕ) : 0 ≤ higherDegreeMass K n := by
  exact sum_nonneg fun P _ => Real.log_nonneg (by exact_mod_cast (prime_norm_gt_one K P).le)

theorem higherDegreeMass_le_theta (n : ℕ) :
    higherDegreeMass K n ≤ (Module.finrank ℚ K : ℝ) * Chebyshev.theta (Real.sqrt n) := by
  have hmap (P : PrimeIdeal K) (hP : P ∈ higherDegreeCut K n) :
      rationalBase P ∈ Nat.primesLE ⌊Real.sqrt (n : ℝ)⌋₊ := by
    obtain ⟨hn,hf⟩ := mem_filter.mp hP
    exact rationalBase_small P ((mem_primeCut K P n).mp hn) hf
  rw [higherDegreeMass, ← sum_fiberwise_of_maps_to (g := rationalBase) hmap,
    Chebyshev.theta_eq_sum_primesLE, Finset.mul_sum]
  refine sum_le_sum fun p hp => local_log_mass_le _ (Nat.mem_primesLE.mp hp).2 ?_
  exact fun P hP => (mem_filter.mp hP).2

theorem higherDegreeMass_le_sqrt (n : ℕ) :
    higherDegreeMass K n ≤ (Module.finrank ℚ K : ℝ) * Real.log 4 * Real.sqrt n := by
  rw [mul_assoc]
  exact (higherDegreeMass_le_theta K n).trans (mul_le_mul_of_nonneg_left
    (Chebyshev.theta_le_log4_mul_x (Real.sqrt_nonneg _)) (Nat.cast_nonneg _))

theorem higherDegreeMass_isBigO {a : ℝ} (ha : 1/2 ≤ a) :
    (fun n => (higherDegreeMass K n : ℂ)) =O[atTop] fun n : ℕ => (n : ℝ)^a := by
  refine Asymptotics.IsBigO.of_bound ((Module.finrank ℚ K : ℝ) * Real.log 4) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (higherDegreeMass_nonneg K n),
    Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ)^a)]
  apply (higherDegreeMass_le_sqrt K n).trans
  rw [Real.sqrt_eq_rpow]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) ha)
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))

theorem degreeOneError_not_isBigO {ρ : ℂ} (hz : continuedZeta K ρ = 0) (hlt : ρ.re < 1)
    {a : ℝ} (ha : 1/2 < a) (hρ : a < ρ.re) :
    ¬ (degreeOneError K =O[atTop] fun n => (n : ℝ)^a) := by
  intro h
  apply thetaError_not_isBigO K hz hlt ha hρ
  exact (h.add (higherDegreeMass_isBigO K ha.le)).congr_left fun n => (thetaError_degrees K n).symm

theorem degreeOneError_exceeds {ρ : ℂ} (hz : continuedZeta K ρ = 0) (hlt : ρ.re < 1)
    {a : ℝ} (ha : 1/2 < a) (hρ : a < ρ.re) (C : ℝ) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ C * (n : ℝ)^a < ‖degreeOneError K n‖ := by
  by_contra! h
  apply degreeOneError_not_isBigO K hz hlt ha hρ
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ)^a)]
  exact h n hn

theorem degreeOneError_right_half_exclusion
    (h : ∀ a : ℝ, 1/2 < a → degreeOneError K =O[atTop] fun n => (n : ℝ)^a)
    {ρ : ℂ} (hr : 1/2 < ρ.re) (hne : ρ ≠ 1) : continuedZeta K ρ ≠ 0 := by
  apply thetaError_right_half_exclusion K _ hr hne
  intro a ha
  exact ((h a ha).add (higherDegreeMass_isBigO K ha.le)).congr_left
    fun n => (thetaError_degrees K n).symm

end FormalDerivativeRiemann.Dedekind
