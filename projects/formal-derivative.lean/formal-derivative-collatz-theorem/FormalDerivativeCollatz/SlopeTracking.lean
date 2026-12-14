import FormalDerivativeCollatz.NormalizedHeight

/-! 对照序列。每步只用指数 1 或 2，按目标高度选乘 3/2 或 3/4。
这一步不要求同一正整数实现整条序列。 -/

namespace FormalDerivativeCollatz

open Finset Function
set_option autoImplicit false
set_option maxHeartbeats 700000

private noncomputable def track (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | i+1 => if 3 * track f i < 4 * f (i+1) then track f i * 3 / 2 else track f i * 3 / 4

theorem track_slope_by_one_two {f : ℕ → ℝ} (hz : f 0 = 1)
    (hm : Monotone f) (hg : ∀ i, 2 * f (i+1) ≤ 3 * f i) :
    ∃ a : ℕ → ℕ, (∀ i, a i = 1 ∨ a i = 2) ∧
      ∀ i, f i ≤ prefixSlope a i ∧ prefixSlope a i ≤ 2 * f i := by
  let a (i : ℕ) : ℕ := if 3 * track f i < 4 * f (i+1) then 1 else 2
  refine ⟨a,fun i => by unfold a; split <;> simp,fun i => ?_⟩
  have he (j : ℕ) : prefixSlope a j = track f j := by
    induction j with
    | zero => simp [prefixSlope,track]
    | succ j ih =>
      rw [prefixSlope_succ,ih,track]
      unfold a
      split <;> norm_num
  rw [he]
  induction i with
  | zero => rw [track,hz]; norm_num
  | succ i ih =>
    have hh : f i ≤ f (i+1) := hm (Nat.le_succ i)
    have hp : 1 ≤ f i := hz ▸ hm (Nat.zero_le i)
    rw [track]
    split <;> constructor <;> linarith [hg i,ih.1,ih.2]

end FormalDerivativeCollatz
