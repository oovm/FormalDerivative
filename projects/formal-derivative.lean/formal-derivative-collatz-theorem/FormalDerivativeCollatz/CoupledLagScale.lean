import FormalDerivativeCollatz.CoupledHeightMean
import FormalDerivativeCollatz.OddPhase

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- Equality at the new endpoint counts as a loss of a strict cut. -/
theorem lag_loss_nat {v w : ℕ} (hw : 0 < w) :
    dyadLoss v w = 1 ↔ ∃ k : ℕ, 0 < k ∧ 2^k*w < v ∧ 3*v+1 ≤ 2^k*(3*w+1) := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < dyadLoss v w by omega)
    exact ⟨i+1,by omega,(mem_filter.mp hi).2⟩
  rintro ⟨_ | i,hk,hl,hu⟩
  · omega
  have hm := Nat.le_mul_of_pos_right (2^(i+1)) hw
  have : i+1 < 2^(i+1) := Nat.lt_two_pow_self
  have hp : 0 < dyadLoss v w :=
    card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),hl,hu⟩⟩
  exact le_antisymm (dyad_loss_one hw) hp

/-- Both endpoint comparisons can be made without signed exponents. -/
theorem lag_loss_scaled {v w : ℕ} (hw : 0 < w) (a b : ℕ)
    (hl : 2^a*w < 2^b*v) (hu : 2^b*(3*v+1) ≤ 2^a*(3*w+1)) :
    dyadLoss v w = 1 := by
  have hab : b < a := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) h
    rw [mul_add,mul_add,mul_one,mul_one,mul_left_comm (2^b) 3,
      mul_left_comm (2^a) 3] at hu
    omega
  apply (lag_loss_nat hw).mpr
  refine ⟨a-b,by omega,?_⟩
  have he : 2^a = 2^b * 2^(a-b) := by rw [← pow_add,Nat.add_sub_of_le hab.le]
  rw [he,mul_assoc] at hl hu
  exact ⟨(Nat.mul_lt_mul_left (by positivity : 0 < 2^b)).mp hl,
    (mul_le_mul_iff_right₀ (by positivity : 0 < (2:ℕ)^b)).mp hu⟩

theorem lag_binary_scaled {u : ℕ} (hu : 0 < u) (b : ℕ) :
    binaryPhase (2^b*u) = b + binaryPhase u := by
  have hp : 0 < log 2 := log_pos (by norm_num)
  unfold binaryPhase
  push_cast
  rw [log_mul (by positivity) (by positivity),log_pow,add_div,
    mul_div_cancel_right₀ _ hp.ne']

theorem lag_binary_lt {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    binaryPhase u < binaryPhase v ↔ u < v := by
  unfold binaryPhase
  rw [div_lt_div_iff_of_pos_right (log_pos (by norm_num : (1:ℝ) < 2)),
    log_lt_log_iff (by positivity) (by positivity)]
  exact Nat.cast_lt

end FormalDerivativeCollatz.Coupling
