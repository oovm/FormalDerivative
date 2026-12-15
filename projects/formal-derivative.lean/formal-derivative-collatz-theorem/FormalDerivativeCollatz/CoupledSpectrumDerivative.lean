import FormalDerivativeCollatz.CoupledSpectrumCover

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Real

theorem FirstEntry.simple {S : Set ℕ} {i a z : ℕ} (h : FirstEntry S i a z) :
    Set.InjOn (fun j => shortcut^[j] i) (Set.Iio a) := by
  have hl : FreshMeeting z 0 i a := by
    refine ⟨h.endpt, fun b hb c hc he => ?_⟩
    have : b = 0 := by omega
    subst b
    refine ⟨rfl, le_antisymm hc (le_of_not_gt ?_)⟩
    intro hh
    apply h.early c hh
    rw [he]
    exact h.mem
  exact hl.simple.2.mono Set.Iio_subset_Iic_self

/-- The normalized derivative of a first arrival differs from reciprocal
source height by a factor between two absolute positive constants. -/
theorem FirstEntry.derivative_bounds {S : Set ℕ} {i a z : ℕ}
    (h : FirstEntry S i a z) (hi : 0 < i) :
    exp (gain i a - log z) ≤ (i:ℝ)⁻¹ ∧
      (i:ℝ)⁻¹ ≤ exp (joinError 0) * exp (gain i a - log z) := by
  have hl := (pathError_between hi a).1
  have hu := pathError_tail (p := 0) hi h.simple
    (fun j _ => by rw [pow_zero]; exact shortcut_pos_iterate hi j)
  unfold pathError at hl hu
  rw [h.endpt] at hl hu
  have he : (i:ℝ)⁻¹ = exp (-log i) := by rw [exp_neg, exp_log (by positivity)]
  rw [he, ← exp_add, exp_le_exp, exp_le_exp]
  unfold gain
  constructor <;> linarith

end FormalDerivativeCollatz.Coupling
