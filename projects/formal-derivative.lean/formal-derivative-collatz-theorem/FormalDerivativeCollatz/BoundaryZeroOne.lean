import FormalDerivativeCollatz.BoundaryBlocks

/-! The common dilation limit has to be a bit, since its average deviation
is bounded by a summable tail. -/

namespace FormalDerivativeCollatz

open Filter Finset Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {P : ℕ → Prop}

theorem bitDeviation_nonneg (P : ℕ → Prop) (c : ℝ) (N : ℕ) :
    0 ≤ bitDeviation P c N := sum_nonneg fun _ _ => abs_nonneg _

theorem bitDeviation_lower (P : ℕ → Prop) (c : ℝ) (N : ℕ) :
    (N:ℝ) * min |c| |1-c| ≤ bitDeviation P c N := by
  calc
    _ = ∑ _k ∈ range N, min |c| |1-c| := by simp
    _ ≤ _ := by
      refine sum_le_sum fun k _ => ?_
      unfold orbitBit
      split
      · exact min_le_right _ _
      · rw [zero_sub,abs_neg]
        exact min_le_left _ _

theorem OrbitInvariant.dyadic_deviation_zero (hP : OrbitInvariant P) (hj : ThinJumps P) :
    Tendsto (fun r : ℕ => bitDeviation P (bitLimit P 1) (2^r) / (2:ℝ)^r)
      atTop (𝓝 0) := by
  let f := fun j : ℕ => splitMass P (2^j) / (2:ℝ)^j / 2
  have ht := tendsto_sum_nat_add f
  refine squeeze_zero (fun r => div_nonneg (bitDeviation_nonneg ..) (by positivity))
    (fun r => ?_) ht
  apply (div_le_div_of_nonneg_right (hP.deviation_bound hj (2^r))
    (by positivity : (0:ℝ) ≤ 2^r)).trans_eq
  rw [← tsum_div_const]
  refine tsum_congr fun j => ?_
  simp only [f,pow_add]
  ring

theorem OrbitInvariant.zero_one_limit (hP : OrbitInvariant P) (hj : ThinJumps P) :
    bitLimit P 1 = 0 ∨ bitLimit P 1 = 1 := by
  have hz : min |bitLimit P 1| |1-bitLimit P 1| ≤ 0 := by
    apply ge_of_tendsto (hP.dyadic_deviation_zero hj)
    filter_upwards with r
    rw [le_div_iff₀ (by positivity),mul_comm]
    simpa using bitDeviation_lower P (bitLimit P 1) (2^r)
  rcases min_le_iff.mp hz with h|h
  · exact Or.inl (abs_nonpos_iff.mp h)
  · exact Or.inr (sub_eq_zero.mp (abs_nonpos_iff.mp h)).symm

end FormalDerivativeCollatz
