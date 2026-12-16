import FormalDerivativeCollatz.CoupledLagScale

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- A loss is exactly a downward crossing of one integer by
    the unwrapped logarithmic separation of the two odd inputs. -/
theorem lag_loss_phase {v w : ℕ} (hv : 0 < v) (hw : 0 < w) :
    dyadLoss v w = 1 ↔ ∃ k : ℤ, k < binaryPhase v - binaryPhase w ∧
      binaryPhase (3*v+1) - binaryPhase (3*w+1) ≤ k := by
  constructor
  · intro h
    obtain ⟨k,_,hl,hu⟩ := (lag_loss_nat hw).mp h
    have hl' := (lag_binary_lt (show 0 < 2^k*w by positivity) hv).mpr hl
    have hu' : binaryPhase (3*v+1) ≤ binaryPhase (2^k*(3*w+1)) := le_of_not_gt (fun he => (not_lt_of_ge hu)
      ((lag_binary_lt (by positivity) (by positivity)).mp he))
    rw [lag_binary_scaled hw] at hl'
    rw [lag_binary_scaled (by positivity)] at hu'
    refine ⟨k,?_⟩
    push_cast
    constructor <;> linarith
  rintro ⟨k,hl,hu⟩
  let a := k.toNat
  let b := (-k).toNat
  have he : (a : ℝ) - b = k := by
    have hh : (a : ℤ) - b = k := by unfold a b; omega
    exact_mod_cast hh
  apply lag_loss_scaled hw a b
  · rw [← lag_binary_lt (by positivity) (by positivity),lag_binary_scaled hw,
      lag_binary_scaled hv]
    linarith
  apply le_of_not_gt
  rw [← lag_binary_lt (by positivity) (by positivity),lag_binary_scaled (by positivity),
    lag_binary_scaled (by positivity)]
  linarith

/-- The error introduced by restoring the odd branch's additive unit. -/
noncomputable def lagError (v : ℕ) : ℝ :=
  binaryPhase (3*v+1) - binaryPhase v - binaryAngle

theorem lag_error_step {v u a : ℕ} (hu : 0 < u) (he : 2^a*u = 3*v+1) :
    lagError v = binaryPhase u - binaryPhase v - binaryAngle + a := by
  rw [lagError,← he,lag_binary_scaled hu]
  ring

theorem lag_error_pos {v : ℕ} (hv : 0 < v) : 0 < lagError v := by
  have h := (lag_binary_lt (show 0 < 3*v by positivity)
    (show 0 < 3*v+1 by positivity)).mpr (Nat.lt_succ_self _)
  have he : binaryPhase (3*v) = binaryAngle + binaryPhase v := by
    unfold binaryPhase binaryAngle
    push_cast
    rw [log_mul (by norm_num) (by positivity),add_div]
  unfold lagError
  linarith

end FormalDerivativeCollatz.Coupling
