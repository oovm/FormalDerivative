import FormalDerivativeCollatz.NormalizedHeight

/-! 逃逸必须使输入偏导的倒数可和。此前只能在每个时间窗口中找到
一个大偏导，现在排除任意晚的有界回落以及调和量级的累计回落。 -/

namespace FormalDerivativeCollatz

open Finset Function
set_option autoImplicit false
set_option maxHeartbeats 700000

open Filter Topology
variable {x a : ℕ → ℕ}

theorem normalized_uniform (h : ∀ i, 2 ^ a i * x (i+1) = 3*x i+1)
    (ho : ∀ i, Odd (x i)) (hi : Injective x) (r : ℕ) :
    (x r : ℝ) / prefixSlope a r ≤ x 0 * Real.exp 992 := by
  have hb := odd_reciprocal_tail h ho hi (range r) 0
    (fun i _ => by rw [pow_zero]; have := Nat.odd_iff.mp (ho i); omega)
  refine (normalized_upper h ho r).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr ?_) (by positivity))
  norm_num at hb
  linarith

theorem inverse_slope_summable (h : ∀ i, 2 ^ a i * x (i+1) = 3*x i+1)
    (ho : ∀ i, Odd (x i)) (hi : Injective x) :
    Summable (fun r => (prefixSlope a r)⁻¹) := by
  apply summable_of_sum_range_le (c := 3 * (x 0 * Real.exp 992 - (x 0 : ℝ)))
    (fun r => (inv_pos.mpr (prefixSlope_pos _ _)).le)
  intro r
  have hb := normalized_uniform h ho hi r
  rw [normalized_prefix h] at hb
  linarith

theorem slope_tendsto_of_summable (hs : Summable (fun r => (prefixSlope a r)⁻¹)) :
    Tendsto (prefixSlope a) atTop atTop := by
  have ht : Tendsto (prefixSlope a)⁻¹ atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hs.tendsto_atTop_zero,
      Eventually.of_forall fun i => inv_pos.mpr (prefixSlope_pos a i)⟩
  simpa using ht.inv_tendsto_nhdsGT_zero

theorem normalized_tendsto (h : ∀ i, 2 ^ a i * x (i+1) = 3*x i+1)
    (ho : ∀ i, Odd (x i)) (hi : Injective x) :
    Tendsto (fun r => (x r : ℝ) / prefixSlope a r) atTop
      (𝓝 ((x 0 : ℝ) + (∑' i, (prefixSlope a i)⁻¹) / 3)) := by
  simp_rw [normalized_prefix h]
  exact tendsto_const_nhds.add ((inverse_slope_summable h ho hi).hasSum.tendsto_sum_nat.div_const 3)

end FormalDerivativeCollatz
