import FormalDerivativeRiemann.DedekindThreeBound

/-!
# 任意数域 ζ 在非零高度的右侧非消失速率
-/

namespace FormalDerivativeRiemann.Dedekind

open Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction NumberField
open scoped nonZeroDivisors
set_option autoImplicit false
set_option maxHeartbeats 900000

variable (K : Type*) [Field K] [NumberField K]


/-- 三个高度中，实轴的三次极点预算和双倍高度的消失量共同控制四次倒数。 -/
theorem inverse_fourth_bound {z : ℂ} (hz : z.re = 0) {σ : ℝ} (hs : 1 < σ) (hσ : σ ≤ 2) :
    ‖((σ:ℂ)-1) / dedekindZeta K (σ+z)‖^4 ≤
      (‖((σ:ℂ)-1) * dedekindZeta K σ‖^3 *
        ‖((σ:ℂ)-1) * dedekindZeta K (σ+(z+z))‖) / Real.exp (threeLog K z 2) := by
  rw [le_div_iff₀ (Real.exp_pos _)]
  apply le_trans (mul_le_mul_of_nonneg_left (threeProd_lower K hz hs hσ) (by positivity))
  have hn : ‖dedekindZeta K (σ+z)‖ ≠ 0 := norm_ne_zero_iff.mpr
    (dedekindZeta_ne_zero K (by simpa [hz]))
  rw [threeProd, norm_div, norm_mul, norm_mul]
  apply le_of_eq
  field_simp
  <;> ring

theorem inverse_vertical_abel {z : ℂ} (hz : z.re = 0) (hz0 : z ≠ 0) :
    Tendsto (fun σ : ℝ => ((σ:ℂ)-1) / dedekindZeta K (σ+z)) (𝓝[>] 1) (𝓝 0) := by
  have h2 := dedekindZeta_vertical_abel K (z := z+z) (by simp [hz])
    (by rw [← two_mul]; exact mul_ne_zero (by norm_num) hz0)
  have hu := (((tendsto_sub_one_mul_dedekindZeta_nhdsGT K).norm.pow 3).mul h2.norm).div_const
    (Real.exp (threeLog K z 2))
  rw [norm_zero, mul_zero, zero_div] at hu
  have h4 : Tendsto (fun σ : ℝ => ‖((σ:ℂ)-1) / dedekindZeta K (σ+z)‖^4) (𝓝[>] 1) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hu
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num : (1:ℝ) < 2))]
      with σ hσ hu'
    exact inverse_fourth_bound K hz hσ (le_of_lt hu')
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [show (4:ℕ) = 2*2 from rfl, pow_mul, Real.sqrt_sq (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h4.sqrt.sqrt

end FormalDerivativeRiemann.Dedekind
