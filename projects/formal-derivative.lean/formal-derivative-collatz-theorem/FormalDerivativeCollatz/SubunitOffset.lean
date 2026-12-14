import FormalDerivativeCollatz.FineCenter
import FormalDerivativeCollatz.CrossingLaps

/-! If the affine offset fits in one input unit then it has at most
two possible values. This is a constraint on an actual orbit word. -/

namespace FormalDerivativeCollatz

open Function
set_option autoImplicit false

theorem oddSteps_head (j n : ℕ) :
    oddSteps (j+1) n = n%2 + oddSteps j (shortcut n) := by
  rw [add_comm j 1, oddSteps_concat, iterate_one]
  simp [oddSteps]

theorem fineOffset_head (j n : ℕ) :
    fineOffset (j+1) n =
      3^oddSteps j (shortcut n) * (n%2) + 2*fineOffset j (shortcut n) := by
  apply Nat.add_left_cancel (n := 3^oddSteps (j+1) n * n)
  rw [← fine_affine, iterate_succ_apply, pow_succ' 2, mul_assoc, fine_affine,
    oddSteps_head, pow_add]
  calc
    _ = 3^oddSteps j (shortcut n) * (2*shortcut n) +
        2*fineOffset j (shortcut n) := by ring
    _ = _ := by rw [twice_shortcut]; ring

private theorem twice_two_pow_le_three {r : ℕ} (h : 2 ≤ r) :
    2*2^r ≤ 3^r := by
  induction r, h using Nat.le_induction with
  | base => decide
  | succ k _ ih => rw [pow_succ, pow_succ]; omega

theorem fineOffset_subunit {j n : ℕ} (h : fineOffset j n < 3^oddSteps j n) :
    fineOffset j n + 2^oddSteps j n = 3^oddSteps j n ∨
    2*fineOffset j n + 2^oddSteps j n = 2*3^oddSteps j n := by
  induction j generalizing n with
  | zero => simp [fineOffset, oddSteps]
  | succ j ih =>
    rw [oddSteps_head, fineOffset_head] at h ⊢
    generalize hr : oddSteps j (shortcut n) = r at h ⊢
    generalize hb : fineOffset j (shortcut n) = b at h ⊢
    have aux : b < 3^r → b + 2^r = 3^r ∨ 2*b + 2^r = 2*3^r := by
      rw [← hb, ← hr]
      exact ih
    rcases Nat.mod_two_eq_zero_or_one n with he|he <;> rw [he] at h ⊢
    · simp only [zero_add, mul_zero] at h ⊢
      have hm := aux (by omega)
      by_cases hh : 2 ≤ r
      · have := twice_two_pow_le_three hh
        omega
      rcases (show r = 0 ∨ r = 1 by omega) with rfl|rfl <;> norm_num at h ⊢ <;> omega
    · simp only [pow_add, pow_one, mul_one] at h ⊢
      have := aux (by omega)
      omega

end FormalDerivativeCollatz
