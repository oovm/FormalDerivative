import FormalDerivativeCollatz.CoupledCutPacking

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

variable {x a : ℕ → ℕ} {q b y : ℕ}

/-- The phase at entry and the total error up to and including the
    chosen point suffice. The target need not belong to the orbit. -/
theorem window_target_at (h : ∀ j, 2^a j*x (j+1) = 3*x j+1)
    (hp : ∀ j, 0 < x j) (hy : 0 < y) {r : ℕ} {k : ℤ}
    (hl : (k:ℝ) < binaryPhase (x b) + r*binaryAngle - binaryPhase y)
    (hu : binaryPhase (x b) + r*binaryAngle - binaryPhase y - k +
      (∑ j ∈ range (r+1), lagError (x (b+j))) ≤ lagError y) :
    dyadLoss (x (b+r)) y = 1 := by
  have ht := cut_level h hp b r
  unfold lagLevel at ht
  have hn : 0 ≤ ∑ j ∈ range r, lagError (x (b+j)) :=
    sum_nonneg (fun j _ => (lag_error_pos (hp _)).le)
  apply (lag_loss_phase (hp _) hy).mpr
  refine ⟨k - (↑(∑ j ∈ range r, a (b+j)) : ℤ),?_⟩
  rw [sum_range_succ] at hu
  unfold lagError at hu ht hn
  rw [Int.cast_sub,Int.cast_natCast]
  constructor <;> linarith only [ht,hn,hl,hu]

/-- A single sufficiently inexpensive finite block hits every target
    whose logarithmic width exceeds the mesh loss and the block error. -/
theorem window_target (h : ∀ j, 2^a j*x (j+1) = 3*x j+1)
    (hp : ∀ j, 0 < x j) (hy : 0 < y) (hq : RotationDenominator q)
    (hw : 4/(q:ℝ) + (∑ j ∈ range q, lagError (x (b+j))) < lagError y) :
    ∃ r < q, dyadLoss (x (b+r)) y = 1 := by
  let B := ∑ j ∈ range q, lagError (x (b+j))
  let c := binaryPhase (x b) - binaryPhase y
  have hw' : 4/(q:ℝ) < c - (c + B - lagError y) := by unfold B; linarith
  obtain ⟨r,hr,k,hl,hu⟩ := lag_mesh hq hw' 0
  have hr' : r < q := by simpa using (mem_Ico.mp hr).2
  have hb : (∑ j ∈ range (r+1), lagError (x (b+j))) ≤ B :=
    sum_le_sum_of_subset_of_nonneg (range_mono hr') (fun j _ _ => (lag_error_pos (hp _)).le)
  unfold c at hl hu
  exact ⟨r,hr',window_target_at h hp hy (k := k) (by linarith) (by linarith)⟩

end FormalDerivativeCollatz.Coupling
