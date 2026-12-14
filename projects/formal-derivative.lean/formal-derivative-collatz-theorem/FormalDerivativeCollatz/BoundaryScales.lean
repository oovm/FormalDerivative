import FormalDerivativeCollatz.BoundaryMass

/-! Doubling and tripling of the same cumulative count.
The errors are controlled by actual changes of the indicator. -/

namespace FormalDerivativeCollatz

open Finset
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {P : ℕ → Prop}

noncomputable def bitTotal (P : ℕ → Prop) (N : ℕ) : ℝ :=
  ∑ i ∈ range N, orbitBit P i

theorem triple_blocks_sum (f : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ range (3*N), f k =
      ∑ k ∈ range N, (f (3*k) + f (3*k+1) + f (3*k+2)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [show 3*n.succ = 3*n+1+1+1 by omega,sum_range_succ,sum_range_succ,
      sum_range_succ,ih,sum_range_succ (fun k => f (3*k) + f (3*k+1) + f (3*k+2))]
    ring

theorem OrbitInvariant.double_error (hP : OrbitInvariant P) (N : ℕ) :
    |bitTotal P (2*N) - 2*bitTotal P N| ≤ splitMass P N := by
  rw [bitTotal,split_pairs_sum,bitTotal,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro k _
  rw [hP.double_bit,show orbitBit P k + orbitBit P (2*k+1) - 2*orbitBit P k =
      edgeLeft P k by unfold edgeLeft oddBit; ring]
  exact le_add_of_nonneg_right (abs_nonneg _)

private theorem triple_cost (a b c d : ℝ) :
    |a+b+c-3*d| ≤ 2*(|b-a|+|c-b|) + 3*|c-d| := by
  have ha := abs_le.mp (le_refl |b-a|)
  have hb := abs_le.mp (le_refl |c-b|)
  have hc := abs_le.mp (le_refl |c-d|)
  rw [abs_le]
  constructor <;> linarith [abs_nonneg (b-a)]

theorem OrbitInvariant.triple_error (hP : OrbitInvariant P) (N : ℕ) :
    |bitTotal P (3*N) - 3*bitTotal P N| ≤ 2*bitVariation P (3*N) + 3*splitMass P N := by
  rw [bitTotal,triple_blocks_sum,bitTotal,mul_sum,← sum_sub_distrib,
    bitVariation,triple_blocks_sum,splitMass,mul_sum,mul_sum,← sum_add_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro k _
  apply (triple_cost ..).trans
  have he : orbitBit P (3*k+2) - orbitBit P k = edgeLeft P k := by
    rw [← hP.odd_bit]; rfl
  rw [he]
  have ha := abs_nonneg (orbitBit P (3*k+2+1) - orbitBit P (3*k+2))
  have hb := abs_nonneg (edgeRight P k)
  change 2 * (|orbitBit P (3*k+1) - orbitBit P (3*k)| +
      |orbitBit P (3*k+2) - orbitBit P (3*k+1)|) + 3 * |edgeLeft P k| ≤ _
  linarith

theorem bitTotal_lipschitz (P : ℕ → Prop) {m n : ℕ} (h : m ≤ n) :
    bitTotal P m ≤ bitTotal P n ∧ bitTotal P n ≤ bitTotal P m + (n-m : ℕ) := by
  classical
  unfold bitTotal
  conv_rhs => lhs; rw [← Nat.add_sub_of_le h,sum_range_add]
  constructor
  · exact sum_le_sum_of_subset_of_nonneg (range_mono h) (by
      intro i _ _; unfold orbitBit; split <;> norm_num)
  · apply add_le_add_right
    calc
      _ ≤ ∑ _i ∈ range (n-m), (1:ℝ) := sum_le_sum (by
        intro i _; unfold orbitBit; split <;> norm_num)
      _ = _ := by simp

end FormalDerivativeCollatz
