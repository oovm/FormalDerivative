import FormalDerivativeRiemann.DedekindBandGlobal

/-! Restore all residue degrees and prime powers before imposing positivity. A single buffer makes the actual centered Euler count nonnegative after subtraction. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Asymptotics
variable (K : Type*) [Field K] [NumberField K]

theorem primeError_upper_tail {a : ℝ} (ha : 1/2 < a) (ha' : a ≤ 1)
    (h : ¬ bandSurplus (primeBandError K) a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, (primeError K n).re ≤ C * (n:ℝ)^a := by
  obtain ⟨D,hD,hd⟩ := splitResidual_global_upper K (by linarith : 0 < a) ha' h
  obtain ⟨B,hB,hb⟩ := ((higherDegreeMass_isBigO K ha.le).add (higherSum_isBigO K ha)).exists_pos
  refine ⟨D+B,by positivity,?_⟩
  filter_upwards [hb.bound, eventually_ge_atTop (1:ℕ)] with n hn hn₁
  change ‖(higherDegreeMass K n : ℂ) + higherSum K n‖ ≤ B * ‖(n:ℝ)^a‖ at hn
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ)^a)] at hn
  have hr := (re_le_norm _).trans hn
  rw [primeError_split,thetaError_degrees,degreeOneError_real,add_assoc,add_re,ofReal_re,add_mul]
  exact add_le_add (hd n hn₁) hr

theorem primeError_upper_all {a : ℝ} (ha : 1/2 < a) (ha' : a ≤ 1)
    (h : ¬ bandSurplus (primeBandError K) a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, (primeError K n).re ≤ C * (n:ℝ)^a := by
  obtain ⟨D,hD,hd⟩ := primeError_upper_tail K ha ha' h
  obtain ⟨N,hN⟩ := eventually_atTop.1 hd
  let H := ∑ i ∈ range N, ‖primeError K i‖
  refine ⟨max D H,hD.trans (le_max_left _ _),fun n => ?_⟩
  rcases le_or_gt N n with hn|hn
  · exact (hN n hn).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  by_cases hz : n = 0
  · rw [hz,show primeError K 0 = 0 by simp [primeError],zero_re]
    exact mul_nonneg (hD.trans (le_max_left _ _)) (by positivity)
  have hh : ‖primeError K n‖ ≤ H := single_le_sum (f := fun i => ‖primeError K i‖)
    (fun _ _ => norm_nonneg _) (mem_range.mpr hn)
  have hx : 1 ≤ (n:ℝ)^a := Real.one_le_rpow
    (by exact_mod_cast (show 1 ≤ n by omega)) (by linarith)
  exact ((re_le_norm _).trans (hh.trans (le_max_right _ _))).trans
    (le_mul_of_one_le_right (hD.trans (le_max_left _ _)) hx)

end FormalDerivativeRiemann.Dedekind
