import FormalDerivativeCollatz.CoupledTernaryExample

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem offset_below_odd (v t : ℕ) : fineOffset t v + 2^t ≤ 3^t := by
  induction t with
  | zero => simp [fineOffset]
  | succ t ih =>
    rw [fineOffset,pow_succ' 2 t,pow_succ' 3 t]
    rcases Nat.mod_two_eq_zero_or_one (shortcut^[t] v) with h|h <;> rw [h] <;>
      norm_num <;> omega

/-- A strict upper endpoint stays strict across the entire binary input block. -/
theorem strict_block_endpoint {v k c : ℕ} (hv : v < 2^k*c) :
    shortcut^[k] v < 3^oddSteps k v*c := by
  induction k generalizing v c with
  | zero => simpa [oddSteps] using hv
  | succ k ih =>
    rw [pow_succ',mul_assoc] at hv
    have h : shortcut v < 2^k*(3^(v%2)*c) := by
      rw [mul_left_comm]
      rcases Nat.mod_two_eq_zero_or_one v with h|h <;> simp [shortcut,h] <;> omega
    rw [iterate_succ_apply,oddSteps_head,pow_add,mul_comm (3^(v%2)),mul_assoc]
    exact ih (c := 3^(v%2)*c) h

theorem suffix_comparison {n v k t : ℕ}
    (ho : 2^t*(shortcut^[t] n+1) = 3^t*(n+1))
    (he : shortcut^[t+k] v = shortcut^[t] n) :
    3^t*n ≤ 3^oddSteps t (shortcut^[k] v)*shortcut^[k] v := by
  rw [iterate_add_apply] at he
  rw [Nat.mul_succ,← he,fine_affine,Nat.mul_succ] at ho
  have := offset_below_odd (shortcut^[k] v) t
  omega

end FormalDerivativeCollatz.Coupling
