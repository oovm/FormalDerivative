import FormalDerivativeCollatz.CoupledLagOffset

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- 把前缀逐段切开。遮去的块只保留长度；其余段各自选取间距，
只计两端都落在该段的奇输入对。最后三个参数为遮去总长、对数与间距和。 -/
inductive LagSplit : ℕ → ℕ → ℕ → ℕ → ℕ → Prop where
  | nil (x : ℕ) : LagSplit x 0 0 0 0
  | mask {x n L P H : ℕ} (a : ℕ) (tail : LagSplit (shortcut^[a] x) n L P H) :
      LagSplit x (a+n) (a+L) P H
  | gap {x n L P H : ℕ} (a h : ℕ) (tail : LagSplit (shortcut^[a] x) n L P H) :
      LagSplit x (a+n) L (lagPairs x a h+P) (h+H)

theorem lagSplit_count {x n L P H : ℕ} (hs : LagSplit x n L P H) :
    2*oddSteps n x ≤ n+L+P+H := by
  induction hs with
  | nil x => simp [oddSteps]
  | @mask x n L P H a _ ih =>
    rw [oddSteps_concat]
    have := prefix_odds_le a x
    omega
  | @gap x n L P H a h _ ih =>
    rw [oddSteps_concat]
    have := lagPairs_bound x a h
    omega

/-- 从同一起点的真实加权高度排除所有足够长的非正分数前缀。 -/
theorem miss_lag_odd_floor {x d n : ℕ} (hx : 0 < x) (hn : ¬HitsOne x)
    (hu : x < 2^d) (ht : 216*d ≤ n) : 5*n < 8*oddSteps n x := by
  have hd : 0 < d := by
    by_contra! h
    rw [show d = 0 by omega,pow_zero] at hu
    omega
  by_contra! hs
  have hl := weighted_drop hx hn (show 0 < n by omega) hs
  have hz := shortcut_pos_iterate hx n
  have hc : x^216 ≤ 2^n * (shortcut^[n] x)^216 := by
    calc
      _ ≤ (2^d)^216 := Nat.pow_le_pow_left hu.le _
      _ = 2^(216*d) := by rw [← pow_mul,mul_comm d 216]
      _ ≤ 2^n := Nat.pow_le_pow_right (by decide) ht
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)
  exact hl.not_ge hc

/-- 独立给出总遮长的控制后，在未遮间隔中强制出现同段奇数对。
误差 E 保留在结论中；无需假设切段位置、个数或间距预先固定。 -/
theorem miss_lagSplit_residual {x d n L P H E : ℕ}
    (hx : 0 < x) (hn : ¬HitsOne x) (hu : x < 2^d) (ht : 216*d ≤ n)
    (hs : LagSplit x n L P H) (hl : 5*L ≤ 3*(P+H)+E) :
    5*n < 32*(P+H)+4*E := by
  have := lagSplit_count hs
  have := miss_lag_odd_floor hx hn hu ht
  omega

end FormalDerivativeCollatz.Coupling
