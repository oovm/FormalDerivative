import FormalDerivativeCollatz.Shortcut

/-! 在固定分支上同时控制输入项与每次加一。按时间展开后，加一的全部
贡献严格小于偏导分子乘以 2^k；因此不需要对分支的排列作任何平均。 -/

namespace FormalDerivativeCollatz

open Finset Function
set_option autoImplicit false
set_option maxHeartbeats 700000

theorem shortcut_affine_upper (k n : ℕ) :
    2 ^ k * shortcut^[k] n < 3 ^ oddSteps k n * (n + 2 ^ k) := by
  induction k with
  | zero => simp [oddSteps]
  | succ k ih =>
    let b := shortcut^[k] n % 2
    have hb : b ≤ 3 ^ oddSteps (k+1) n :=
      (show b ≤ 1 by unfold b; omega).trans (Nat.one_le_pow _ 3 (by decide))
    calc
      _ = 3 ^ b * (2 ^ k * shortcut^[k] n) + 2 ^ k * b := by
        rw [pow_succ,iterate_succ_apply',mul_assoc,twice_shortcut]
        unfold b
        ring
      _ < 3 ^ b * (3 ^ oddSteps k n * (n + 2 ^ k)) + 2 ^ k * 3 ^ oddSteps (k+1) n :=
        Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left ih (by positivity))
          (Nat.mul_le_mul_left _ hb)
      _ = _ := by
        rw [oddSteps_succ,pow_add,pow_succ 2 k]
        unfold b
        ring

theorem shortcut_small_of_few_odd {n r : ℕ} (hn : n < 32 ^ r)
    (ho : oddSteps (5*r) n ≤ 3*r) :
    shortcut^[5*r] n < 2 * 27 ^ r := by
  have h := shortcut_affine_upper (5*r) n
  rw [pow_mul, show 2 ^ 5 = 32 by decide] at h
  suffices 32 ^ r * shortcut^[5*r] n < 32 ^ r * (2 * 27 ^ r) from
    Nat.lt_of_mul_lt_mul_left this
  calc
    _ < _ := h
    _ ≤ 3 ^ (3*r) * (32 ^ r + 32 ^ r) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ho) (by omega)
    _ = _ := by rw [pow_mul,show 3 ^ 3 = 27 by decide]; ring

end FormalDerivativeCollatz
