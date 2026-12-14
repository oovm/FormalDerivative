import FormalDerivativeCollatz.SlopeTracking
import FormalDerivativeCollatz.EscapePower
import Mathlib.Analysis.PSeries

/-! 真实分支中的可选指数只取 1 与 2，也能安排级数收敛、偏导却只有
略高于线性的增长率。这些序列不能有共同的正整数起点。 -/

namespace FormalDerivativeCollatz

open Finset Function
set_option autoImplicit false
set_option maxHeartbeats 700000

theorem summable_power_schedule {b : ℝ} (hb : 1 < b) (hu : b ≤ 2) :
    ∃ a : ℕ → ℕ, (∀ i, a i = 1 ∨ a i = 2) ∧ Summable (fun i => (prefixSlope a i)⁻¹) ∧
      ∀ i : ℕ, prefixSlope a i ≤ 2 * ((i : ℝ) + 1) ^ b := by
  let f : ℕ → ℝ := fun i => (((i:ℝ) + 5) / 5) ^ b
  have hb' : 0 ≤ b := by linarith
  have hz : f 0 = 1 := by norm_num [f]
  have hm : Monotone f := by
    intro i j hij
    unfold f
    gcongr
  have hg (i : ℕ) : 2 * f (i+1) ≤ 3 * f i := by
    have hq : (6/5:ℝ) ^ b ≤ 3/2 := by
      refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 6/5) hu).trans ?_
      norm_num
    have h : f (i+1) ≤ ((6/5:ℝ) * (((i:ℝ) + 5) / 5)) ^ b := by
      apply Real.rpow_le_rpow (by positivity) _ hb'
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) i]
    rw [Real.mul_rpow (by norm_num) (by positivity)] at h
    have hp : 0 ≤ f i := by unfold f; positivity
    have he := h.trans (mul_le_mul_of_nonneg_right hq hp)
    linarith
  obtain ⟨a,ha,hs⟩ := track_slope_by_one_two hz hm hg
  refine ⟨a,ha,?_,fun i => (hs i).2.trans ?_⟩
  · have ht := ((Real.summable_one_div_nat_add_rpow 5 b).mpr hb).mul_left ((5:ℝ) ^ b)
    refine Summable.of_nonneg_of_le (fun i => (inv_pos.mpr (prefixSlope_pos a i)).le)
      (fun i => ?_) ht
    have hp : 0 < f i := by unfold f; positivity
    refine ((inv_le_inv₀ (prefixSlope_pos _ _) hp).mpr (hs i).1).trans_eq ?_
    dsimp only [f]
    rw [abs_of_pos (by positivity : 0 < (i:ℝ)+5),Real.div_rpow (by positivity) (by norm_num),
      inv_div,one_div,div_eq_mul_inv]
  · unfold f
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.rpow_le_rpow (by positivity) _ hb'
    linarith [Nat.cast_nonneg (α := ℝ) i]

end FormalDerivativeCollatz
