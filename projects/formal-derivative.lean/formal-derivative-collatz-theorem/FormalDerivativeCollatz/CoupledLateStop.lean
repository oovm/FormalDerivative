import FormalDerivativeCollatz.CoupledLateLag

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- A lower bound for nonzero clock differences up to the indicated lag.
    It quantifies over arbitrary lengths, and may be estimated arithmetically. -/
def ClockGap (J : ℕ) (g : ℝ) : Prop :=
  ∀ x y l m : ℕ, l ≠ m → l-m+(m-l) ≤ J → g ≤ |clockForm x y l m|

theorem integer_clock_gap (J : ℕ) : ClockGap J (1/((2:ℝ)^J+1)) := by
  intro x y l m hne hj
  exact (one_div_le_one_div_of_le (by positivity) (add_le_add_left
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj) _)).trans (late_lag_gap hne)

theorem high_first_lag {x y l m p J : ℕ} {g : ℝ} (hg : ClockGap J g)
    (hx : 0 < x) (hxy : x ≤ y)
    (he : shortcut^[l] x = shortcut^[m] y)
    (hfirst : ∀ a ≤ l, ∀ b ≤ m, shortcut^[a] x = shortcut^[b] y → l+m ≤ a+b)
    (ha : ∀ j < l, 32^p ≤ shortcut^[j] x) (hb : ∀ j < m, 32^p ≤ shortcut^[j] y)
    (hw : ((y:ℝ)-x)/x + joinError p < g) :
    l = m ∨ J < l-m+(m-l) := by
  obtain ⟨hi,hj⟩ := meet_no_cycle_needed he hfirst
  by_cases heq : l = m
  · exact Or.inl heq
  exact Or.inr (lt_of_not_ge (fun h =>
    hw.not_ge ((hg x y l m heq h).trans (meet_above_floor hx hxy he ha hb hi hj))))

/-- Include the actual first value below H; all paid inputs precede it. -/
def AboveUntil (x H l : ℕ) : Prop := ∀ j < l, H ≤ shortcut^[j] x

theorem separate_until_drop {x y H J l m : ℕ} {g : ℝ} (hg : ClockGap J g)
    (hx : 0 < x) (hxy : x ≤ y) (hc : y ≤ 2*x) (hh : 0 < H)
    (hl : l ≤ J) (hm : m ≤ J)
    (hw : ((y:ℝ)-x)/x + (J:ℝ)/(3*H) < g)
    (hs : x < y → J*y < H*(y-x))
    (ha : AboveUntil x H l) (hb : AboveUntil y H m)
    (he : shortcut^[l] x = shortcut^[m] y) : x = y ∧ l = m := by
  have ht : l = m := by
    by_contra hn
    have hu := (hg x y l m hn (by omega)).trans (meet_below_clock hx hxy hh he ha hb)
    exact hw.not_ge (hu.trans (add_le_add_right (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (max_le hl hm)) (by positivity)) _))
  subst m
  refine ⟨le_antisymm hxy (le_of_not_gt ?_),rfl⟩
  intro h
  exact (hs h).not_ge ((meet_same_time_floor hx h hc hh he ha hb).trans
    (Nat.mul_le_mul_right _ hl))

end FormalDerivativeCollatz.Coupling
