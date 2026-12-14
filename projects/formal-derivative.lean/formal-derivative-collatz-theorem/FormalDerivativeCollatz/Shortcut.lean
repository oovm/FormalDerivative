import FormalDerivativeCollatz.Word

/-!
# 合并一次除二后的真实迭代

偶数走 n/2，奇数走 (3n+1)/2。固定前 k 步的分支后，输入偏导是
3^o / 2^k。把起点移动 2^k d 就能直接在整数中读出分子 3^o。
-/

namespace FormalDerivativeCollatz

open Finset Function
set_option autoImplicit false
set_option maxHeartbeats 700000

def shortcut (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

theorem twice_shortcut (n : ℕ) :
    2 * shortcut n = 3 ^ (n % 2) * n + n % 2 := by
  rcases Nat.mod_two_eq_zero_or_one n with h|h <;> simp [shortcut,h] <;> omega

theorem shortcut_pos {n : ℕ} (hn : 0 < n) : 0 < shortcut n := by
  unfold shortcut
  split <;> omega

theorem shortcut_add_pair (n d : ℕ) :
    shortcut (n + 2 * d) = shortcut n + 3 ^ (n % 2) * d := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by decide)
  rw [twice_shortcut, mul_add 2 (shortcut n), twice_shortcut, Nat.add_mul_mod_self_left]
  ring

def oddSteps : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => oddSteps k n + (shortcut^[k] n) % 2

theorem oddSteps_succ (k n : ℕ) :
    oddSteps (k+1) n = oddSteps k n + (shortcut^[k] n) % 2 := rfl

theorem shortcut_lift (k n d : ℕ) :
    oddSteps k (n + 2 ^ k * d) = oddSteps k n ∧
    shortcut^[k] (n + 2 ^ k * d) = shortcut^[k] n + 3 ^ oddSteps k n * d := by
  induction k generalizing d with
  | zero => simp [oddSteps]
  | succ k ih =>
    rw [pow_succ, mul_assoc]
    obtain ⟨ho, hx⟩ := ih (2*d)
    rw [oddSteps_succ, oddSteps_succ, ho, iterate_succ_apply', iterate_succ_apply',
      hx, show 3 ^ oddSteps k n * (2*d) = 2 * (3 ^ oddSteps k n * d) by ring,
      Nat.add_mul_mod_self_left, shortcut_add_pair, pow_add]
    exact ⟨rfl, by ring⟩

end FormalDerivativeCollatz
