import FormalDerivativeCollatz.ShiftedRun
import FormalDerivativeCollatz.NormalizedHeight

/-! 固定原轨道的起点。即使从很晚的时刻 i 才开始连续取指数一，
这一段延伸到的最远时刻也受 i 与同一初值限制。 -/

namespace FormalDerivativeCollatz

open Finset Function
set_option autoImplicit false
set_option maxHeartbeats 700000

noncomputable def runRatio : ℝ := Real.log 3 / Real.log 2

theorem runRatio_gt_one : 1 < runRatio :=
  (one_lt_div (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr
    (Real.log_lt_log (by norm_num) (by norm_num))

theorem unit_run_log_height (x a : ℕ → ℕ)
    (h : ∀ i, 2 ^ a i * x (i + 1) = 3 * x i + 1)
    (ho : ∀ i, Odd (x i)) {i t : ℕ}
    (hw : ∀ k < t, a (i + k) = 1) :
    (↑(i+t+1) : ℝ) * Real.log 2 ≤ i * Real.log 3 + Real.log (x 0 + 1 : ℝ) := by
  have he : (2:ℝ) ^ (i+t+1) ≤ 3 ^ i * (x 0 + 1 : ℝ) := by
    exact_mod_cast unit_run_height x a h ho hw
  have hh := Real.log_le_log (by positivity) he
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at hh
  exact hh

/-- 权重只依赖最初的正整数，不随窗口重选。 -/
noncomputable def runPotential (n r : ℕ) : ℝ :=
  r * (Real.log 3 - Real.log 2) + Real.log (n + 1 : ℝ)

theorem unit_run_potential (x a : ℕ → ℕ)
    (h : ∀ i, 2 ^ a i * x (i + 1) = 3 * x i + 1)
    (ho : ∀ i, Odd (x i)) {i t : ℕ}
    (hw : ∀ k < t, a (i + k) = 1) :
    runPotential (x 0) (i+t+1) ≤ runRatio * runPotential (x 0) i := by
  have he := unit_run_log_height x a h ho hw
  have hg := sub_pos.mpr (Real.log_lt_log (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) < 3))
  unfold runPotential runRatio
  rw [div_mul_eq_mul_div, le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
  linarith only [mul_le_mul_of_nonneg_right he hg.le]

end FormalDerivativeCollatz
