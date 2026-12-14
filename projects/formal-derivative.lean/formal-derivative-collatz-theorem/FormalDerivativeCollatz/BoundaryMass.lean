import FormalDerivativeCollatz.BoundaryLift

/-! Count all neighboring differences from the selected pairs.
All initial segments here start at zero and exclude their right end. -/

namespace FormalDerivativeCollatz

open Finset
set_option autoImplicit false
set_option maxHeartbeats 750000

noncomputable def jumpMass (P : ℕ → Prop) (N : ℕ) : ℝ :=
  ∑ k ∈ range N, |pairJump P k|

noncomputable def splitMass (P : ℕ → Prop) (N : ℕ) : ℝ :=
  ∑ k ∈ range N, (|edgeLeft P k| + |edgeRight P k|)

noncomputable def bitVariation (P : ℕ → Prop) (N : ℕ) : ℝ :=
  ∑ k ∈ range N, |orbitBit P (k+1) - orbitBit P k|

variable {P : ℕ → Prop}

theorem split_pairs_sum (f : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ range (2*N), f k = ∑ k ∈ range N, (f (2*k) + f (2*k+1)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [show 2*n.succ = 2*n+1+1 by omega,sum_range_succ,sum_range_succ,ih,
      sum_range_succ (fun k => f (2*k) + f (2*k+1)),add_assoc]

theorem OrbitInvariant.variation_exact (hP : OrbitInvariant P) (N : ℕ) :
    bitVariation P (2*N) = splitMass P N := by
  rw [bitVariation,split_pairs_sum,splitMass]
  apply sum_congr rfl
  intro k _
  rw [(hP.full_jump k).1,show 2*k+1+1 = 2*k+2 by omega,
    abs_sub_comm (orbitBit P (2*k+2)),(hP.full_jump k).2]

theorem jumpMass_mono (P : ℕ → Prop) : Monotone (jumpMass P) :=
  fun _ _ h => sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => abs_nonneg _)

theorem OrbitInvariant.split_mass_step (hP : OrbitInvariant P) (N : ℕ) :
    splitMass P (2*N) ≤ splitMass P N + 4 * jumpMass P (2*N) := by
  have hu : ∑ k ∈ range N, |pairJump P (2*k+1)| ≤ jumpMass P (2*N) := by
    rw [jumpMass,split_pairs_sum]
    exact sum_le_sum (fun i _ => le_add_of_nonneg_left (abs_nonneg _))
  have hv := jumpMass_mono P (show N ≤ 2*N by omega)
  calc
    _ ≤ splitMass P N + 2 * jumpMass P N + 2 * ∑ k ∈ range N, |pairJump P (2*k+1)| := by
      rw [splitMass,split_pairs_sum,splitMass,jumpMass,mul_sum,mul_sum,
        ← sum_add_distrib,← sum_add_distrib]
      apply sum_le_sum
      intro k _
      rw [hP.left_even,hP.right_even,hP.left_odd,hP.right_odd,abs_neg]
      linarith [abs_add_le (edgeLeft P k) (pairJump P k),
        abs_sub (edgeRight P k) (pairJump P (2*k+1))]
    _ ≤ _ := by linarith

theorem OrbitInvariant.split_mass_dyadic (hP : OrbitInvariant P) (N j : ℕ) :
    splitMass P (2^j*N) ≤ splitMass P N +
      4 * ∑ i ∈ range j, jumpMass P (2^(i+1)*N) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ,pow_succ',mul_assoc]
    linarith [hP.split_mass_step (2^j*N)]

end FormalDerivativeCollatz
