import FormalDerivativeCollatz.CoupledKeptWindow

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- 两个输入均在前 n 步中，且相距 h。按较早位置计数，允许重叠。 -/
def lagPairs (x n h : ℕ) : ℕ :=
  ∑ t ∈ range (n-h), (shortcut^[t] x % 2) * (shortcut^[t+h] x % 2)

theorem lag_odd_sum (n x : ℕ) :
    oddSteps n x = ∑ t ∈ range n, shortcut^[t] x % 2 := by
  induction n with
  | zero => simp [oddSteps]
  | succ n ih => rw [oddSteps_succ,ih,sum_range_succ]

/-- 第一段和它的平移共同计入的奇输入必须在相交处付出一次奇数对。
起点附近和末端各有至多 h 个没有配对的位置。 -/
theorem lagPairs_bound (x n h : ℕ) :
    2*oddSteps n x ≤ n+h+lagPairs x n h := by
  by_cases hn : n < h
  · have := prefix_odds_le n x
    omega
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hn)
  have ha := oddSteps_concat x h m
  have hb := oddSteps_concat x m h
  rw [add_comm m h] at hb
  have hc := prefix_odds_le h x
  have hd := prefix_odds_le h (shortcut^[m] x)
  have hp : oddSteps m x + oddSteps m (shortcut^[h] x) ≤ m + lagPairs x (h+m) h := by
    rw [lag_odd_sum,lag_odd_sum,lagPairs,Nat.add_sub_cancel_left]
    have hu : m = ∑ _i ∈ range m, (1:ℕ) := by simp
    conv_rhs => lhs; rw [hu]
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [iterate_add_apply]
    rcases Nat.mod_two_eq_zero_or_one (shortcut^[i] x) with hi|hi <;>
      rw [hi] <;> omega
  omega

/-- 截去左端后，后缀内部的奇数对不增加。 -/
theorem lagPairs_suffix (x a b h : ℕ) :
    lagPairs (shortcut^[a] x) b h ≤ lagPairs x (a+b) h := by
  by_cases hb : b ≤ h
  · simp [lagPairs,Nat.sub_eq_zero_of_le hb]
  unfold lagPairs
  rw [show a+b-h = a+(b-h) by omega,sum_range_add]
  refine le_trans ?_ (Nat.le_add_left _ _)
  apply sum_le_sum
  intro i _
  rw [← iterate_add_apply,← iterate_add_apply,add_comm a i,add_right_comm i h a]

/-- 同一个间隔的所有后缀共用一次奇数对计数。 -/
theorem lagPairs_suffix_score (x a b h : ℕ) :
    8*oddSteps b (shortcut^[a] x) ≤ 5*b + 3*(lagPairs x (a+b) h+h) := by
  have := lagPairs_suffix x a b h
  have := lagPairs_bound (shortcut^[a] x) b h
  have := prefix_odds_le b (shortcut^[a] x)
  omega

end FormalDerivativeCollatz.Coupling
