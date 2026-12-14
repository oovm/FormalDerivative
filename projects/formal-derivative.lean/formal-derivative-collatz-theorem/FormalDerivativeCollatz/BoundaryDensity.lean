import FormalDerivativeCollatz.BoundaryZeroOne
import Mathlib.Data.Nat.Log

/-! Passage from dyadic deviations to ordinary natural density. -/

namespace FormalDerivativeCollatz

open Filter Finset Topology
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {P : ℕ → Prop}

theorem bitDeviation_mono (P : ℕ → Prop) (c : ℝ) : Monotone (bitDeviation P c) :=
  fun _ _ h => sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => abs_nonneg _)

theorem bitDeviation_next_power (P : ℕ → Prop) (c : ℝ) {n : ℕ} (hn : 0 < n) :
    bitDeviation P c n / n ≤
      2 * (bitDeviation P c (2^(Nat.log 2 n+1)) / (2:ℝ)^(Nat.log 2 n+1)) := by
  have hu := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  have hl : (2:ℝ)^(Nat.log 2 n) ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  rw [pow_succ (2:ℝ),← div_div,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact div_le_div₀ (bitDeviation_nonneg ..) (bitDeviation_mono P c hu) (by positivity) hl

theorem OrbitInvariant.mean_deviation_zero (hP : OrbitInvariant P) (hj : ThinJumps P) :
    Tendsto (fun n : ℕ => bitDeviation P (bitLimit P 1) n / n) atTop (𝓝 0) := by
  have hg : Tendsto (fun n : ℕ => Nat.log 2 n+1) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop (2^k)] with n hn
    exact (Nat.le_log_of_pow_le (by decide : 1 < 2) hn).trans (Nat.le_succ _)
  have ht := ((hP.dyadic_deviation_zero hj).comp hg).const_mul (2:ℝ)
  rw [mul_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun n => div_nonneg (bitDeviation_nonneg ..) (by positivity))
    ((eventually_gt_atTop 0).mono fun _ hn => bitDeviation_next_power P _ hn)

theorem count_density_distance (P : ℕ → Prop) (c : ℝ) {n : ℕ} (hn : 0 < n) :
    dist (bitTotal P n / n) c ≤ bitDeviation P c n / n := by
  have hs : bitTotal P n / n - c = (∑ k ∈ range n, (orbitBit P k - c)) / (n:ℝ) := by
    rw [sum_sub_distrib,bitTotal,sum_const,card_range,nsmul_eq_mul,sub_div,
      mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0)]
  rw [Real.dist_eq,hs,abs_div,abs_of_pos (by positivity : (0:ℝ) < n)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs ..) (by positivity)

theorem OrbitInvariant.natural_density_zero_one (hP : OrbitInvariant P) (hj : ThinJumps P) :
    ∃ c : ℝ, (c = 0 ∨ c = 1) ∧
      Tendsto (fun n : ℕ => bitTotal P n / n) atTop (𝓝 c) ∧
      ∀ n, bitDeviation P c n ≤ ∑' j : ℕ, splitMass P (2^j*n) / (2:ℝ)^j / 2 := by
  refine ⟨bitLimit P 1,hP.zero_one_limit hj,?_,hP.deviation_bound hj⟩
  exact tendsto_iff_dist_tendsto_zero.2
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hP.mean_deviation_zero hj) (Eventually.of_forall fun _ => dist_nonneg)
      ((eventually_gt_atTop 0).mono fun _ hn => count_density_distance P _ hn))

theorem missesOne_density_zero_one (hj : ThinJumps MissesOne) :
    ∃ c : ℝ, (c = 0 ∨ c = 1) ∧
      Tendsto (fun n : ℕ => bitTotal MissesOne n / n) atTop (𝓝 c) := by
  obtain ⟨c,hc,ht,_⟩ := missesOne_invariant.natural_density_zero_one hj
  exact ⟨c,hc,ht⟩

end FormalDerivativeCollatz
