module

public import FormalDerivativeElementary.TrimmedSample
import Mathlib.Tactic

public section

/-! Compare a moving weighted window with all sampled trimmed lifts of the ambient finite set. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped Classical

/-- The window Q may move with x, but the mesh and its ambient sample P
are fixed. The two error terms charge total mass and discarded mass separately. -/
theorem dispersedMesh.sample_sum {α : Type*} {P Q : Finset α} {y : α → ℝ}
    {N n : ℕ} {L ε x : ℝ} {c : ℕ → ℝ} (h : dispersedMesh P y N L ε c)
    (hN : 0 < N) (hL : 0 < L) (hn : 0 < n) {W : ℝ → ℝ} (hw : ∀ z, 0 ≤ W z)
    (hcap : ∀ z, W z ≤ 1) (hlip : ∀ u v, |W u - W v| ≤ |u-v|)
    (ω : α → ℝ) (hω : ∀ p ∈ P, 0 ≤ ω p) (hsub : Q ⊆ P)
    (hz : ∀ p ∈ Q, |y p + x| ≤ n*L/2) :
    ∑ p ∈ Q, ω p * W (y p + x) ≤
      (∑ p ∈ P, ω p * trimmedSample N n L ε c W (y p + x)) +
      (∑ p ∈ P, ω p) * (2*(L/N)) +
      ∑ p ∈ boundaryHits P y N c L ε (edgePeriods n) x, ω p := by
  let E := boundaryHits P y N c L ε (edgePeriods n) x
  let F := fun p => ω p * trimmedSample N n L ε c W (y p + x) +
    ω p * (2*(L/N)) + (if p ∈ E then ω p else 0)
  have h0 (p : α) (hp : p ∈ P) :
      0 ≤ ω p * trimmedSample N n L ε c W (y p + x) + ω p * (2*(L/N)) :=
    add_nonneg (mul_nonneg (hω p hp) (trimmedSample_nonneg _ _ _ _ _ hw _))
      (mul_nonneg (hω p hp) (by positivity))
  calc
    _ ≤ ∑ p ∈ Q, F p := by
      refine sum_le_sum fun p hp => ?_
      have hwp := hω p (hsub hp)
      unfold F
      by_cases he : p ∈ E
      · rw [ite_eq_left he]
        exact (mul_le_of_le_one_right hwp (hcap _)).trans (le_add_of_nonneg_left (h0 p (hsub hp)))
      · rw [ite_eq_right he,add_zero,← mul_add]
        exact mul_le_mul_of_nonneg_left
          (h.sample_lower hN hL hn hw hlip (hsub hp) (hz p hp) he) hwp
    _ ≤ ∑ p ∈ P, F p := by
      refine sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => add_nonneg (h0 p hp) ?_
      split
      · exact hω p hp
      · exact le_rfl
    _ = _ := by
      have he : P.filter (fun p => p ∈ E) = E := by
        rw [filter_mem_eq_inter,inter_eq_right.mpr (show E ⊆ P from filter_subset _ _)]
      unfold F
      rw [sum_add_distrib,sum_add_distrib,← sum_mul,← sum_filter,he]

end FormalDerivativeElementary
