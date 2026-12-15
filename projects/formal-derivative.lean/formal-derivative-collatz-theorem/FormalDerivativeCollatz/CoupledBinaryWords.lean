import FormalDerivativeCollatz.CoupledBinarySlopes

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem parity_word_mod {k x y : ℕ}
    (h : ∀ l < k, shortcut^[l] x % 2 = shortcut^[l] y % 2) :
    x ≡ y [MOD 2^k] := by
  induction k generalizing x y with
  | zero => simp [Nat.ModEq]; omega
  | succ k ih =>
    have he : x%2 = y%2 := h 0 (by omega)
    have hn : shortcut x ≡ shortcut y [MOD 2^k] := by
      apply ih
      intro l hl
      simpa only [iterate_succ_apply] using h (l+1) (by omega)
    have hs := hn.mul_left' 2
    rw [twice_shortcut,twice_shortcut,he,← pow_succ'] at hs
    exact Nat.ModEq.cancel_left_of_coprime
      (((by decide : Nat.Coprime 2 3).pow_left (k+1)).pow_right (y%2))
      (Nat.ModEq.add_right_cancel' _ hs)

theorem distinct_row_words {a r s k : ℕ} (hr : r < 2^k) (hs : s < 2^k) (hne : r ≠ s) :
    ∃ l < k, shortcut^[l] (2^k*a+r) % 2 ≠ shortcut^[l] (2^k*a+s) % 2 := by
  by_contra! h
  exact hne ((Nat.ModEq.add_left_cancel' _ (parity_word_mod h)).eq_of_lt_of_lt hr hs)

theorem distinct_middle_words {x y k : ℕ} (hx : 0 < x) (hy : 0 < y)
    (h : ¬ x ≡ y [MOD 2^k]) :
    ∃ l < k, shortcut^[l] (9*x-1) % 2 ≠ shortcut^[l] (9*y-1) % 2 := by
  by_contra! he
  have hm := (parity_word_mod he).add_right 1
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 9*x),Nat.sub_add_cancel (by omega : 1 ≤ 9*y)] at hm
  exact h (Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 2 9).pow_left k) hm)

/- Even on the prescribed residue, the two terminal values and the two slopes
    together need not recover the initial suffix. -/
set_option maxRecDepth 4000 in
theorem two_row_collision :
    866%3 = 2 ∧ 869%3 = 2 ∧
    ∀ v ∈ ({866,869} : Finset ℕ),
      oddSteps 12 v = 5 ∧ oddSteps 12 (9*v-1) = 4 ∧
      shortcut^[12] v = 53 ∧ shortcut^[12] (9*v-1) = 155 := by
  simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
  decide +kernel

end FormalDerivativeCollatz.Coupling
