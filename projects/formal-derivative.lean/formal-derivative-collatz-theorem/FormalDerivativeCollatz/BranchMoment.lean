import FormalDerivativeCollatz.Shortcut

/-! 在完整的二进剩余系上计算偏导分子对应的倾斜权重。每个长度 k 的
分支分裂成两个长度 k+1 的分支，下一次奇偶读数恰好互补。 -/

namespace FormalDerivativeCollatz

open Finset Function
set_option autoImplicit false
set_option maxHeartbeats 700000

theorem branch_pair_weight (k n : ℕ) :
    2 ^ oddSteps (k+1) n + 2 ^ oddSteps (k+1) (2^k + n) = 3 * 2 ^ oddSteps k n := by
  have h := shortcut_lift k n 1
  rw [mul_one,mul_one,add_comm n] at h
  have hp : (3 ^ oddSteps k n) % 2 = 1 := Nat.odd_iff.mp ((by decide : Odd 3).pow)
  rw [oddSteps_succ,oddSteps_succ,h.1,h.2,pow_add,pow_add]
  rcases Nat.mod_two_eq_zero_or_one (shortcut^[k] n) with he|he
  · rw [show (shortcut^[k] n + 3 ^ oddSteps k n) % 2 = 1 by omega,he]
    ring
  · rw [show (shortcut^[k] n + 3 ^ oddSteps k n) % 2 = 0 by omega,he]
    ring

theorem branch_weight_sum (k : ℕ) :
    ∑ n ∈ range (2^k), 2 ^ oddSteps k n = 3 ^ k := by
  induction k with
  | zero => simp [oddSteps]
  | succ k ih =>
    rw [pow_succ 2 k,mul_two,sum_range_add,← sum_add_distrib]
    simp_rw [branch_pair_weight]
    rw [← mul_sum,ih,pow_succ']

end FormalDerivativeCollatz
