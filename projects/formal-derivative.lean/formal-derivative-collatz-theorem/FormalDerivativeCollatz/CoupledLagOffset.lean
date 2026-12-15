import FormalDerivativeCollatz.CoupledLagPairs
import FormalDerivativeCollatz.FineCenter

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

set_option maxHeartbeats 1800000

/-- 在实际分支里找一个后缀，使其输入偏导控制所有加一项的平均贡献。
允许选空后缀，也允许整个间隔为空。 -/
theorem fineOffset_dominant_suffix (x g : ℕ) :
    ∃ a b : ℕ, g = a+b ∧
      fineOffset g x ≤ g * (2^a * 3^oddSteps b (shortcut^[a] x)) := by
  induction g with
  | zero => exact ⟨0,0,rfl,by simp [fineOffset]⟩
  | succ g ih =>
    obtain ⟨a,b,hab,hb⟩ := ih
    let e := shortcut^[g] x % 2
    let M := 2^a * 3^oddSteps (b+1) (shortcut^[a] x)
    have hm : M = 3^e * (2^a * 3^oddSteps b (shortcut^[a] x)) := by
      unfold M e
      rw [oddSteps_succ,← iterate_add_apply,add_comm b a,← hab,pow_add]
      ring
    have ht : fineOffset (g+1) x ≤ (g+1) * max M (2^(g+1)) := by
      rw [fineOffset,add_mul g 1,one_mul]
      apply Nat.add_le_add
      · refine le_trans (Nat.mul_le_mul_left (3^e) hb) ?_
        rw [mul_left_comm (3^e) g,← hm]
        exact Nat.mul_le_mul_left _ (le_max_left _ _)
      refine le_trans ?_ (le_max_right _ _)
      rw [pow_succ]
      exact Nat.mul_le_mul_left _ (by omega)
    rcases le_total M (2^(g+1)) with h|h
    · rw [max_eq_right h] at ht
      exact ⟨g+1,0,by omega,by simpa [oddSteps] using ht⟩
    rw [max_eq_left h] at ht
    exact ⟨a,b+1,by omega,ht⟩

/-- 按给定间距收费。没有端点奇偶限制，也不必把最后一条奇串补齐。 -/
theorem fineOffset_lag_bound (x g h : ℕ) :
    fineOffset g x ^ 5 ≤ g^5 * 2^(5*g+3*(lagPairs x g h+h)) := by
  obtain ⟨a,b,rfl,hb⟩ := fineOffset_dominant_suffix x g
  refine (Nat.pow_le_pow_left hb 5).trans ?_
  rw [mul_pow,mul_pow,← pow_mul 2 a,← pow_mul 3, mul_comm (oddSteps _ _) 5,pow_mul 3 5]
  apply Nat.mul_le_mul_left
  have hp := Nat.pow_le_pow_left (show 3^5 ≤ (2:ℕ)^8 by decide)
    (oddSteps b (shortcut^[a] x))
  refine (Nat.mul_le_mul_left _ hp).trans ?_
  rw [← pow_mul,← pow_add]
  have := lagPairs_suffix_score x a b h
  exact Nat.pow_le_pow_right (by decide) (by omega)

end FormalDerivativeCollatz.Coupling
