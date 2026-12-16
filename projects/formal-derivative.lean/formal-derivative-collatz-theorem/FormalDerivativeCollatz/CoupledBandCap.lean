import FormalDerivativeCollatz.CoupledBandEndpoints

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- Cap the height at a low threshold. Odd inputs whose successor
    stays below the cap gain one unit. Only low even inputs can lose it. -/
theorem rank_cap_step {y b : ℕ} (hy : 0 < y) :
    min (rankHeight y) (rankHeight b) +
      (if y%2 = 1 ∧ 2*y ≤ b then 1 else 0) ≤
    min (rankHeight (shortcut y)) (rankHeight b) +
      2*(if y%2 = 0 ∧ y < 2*b then 1 else 0) := by
  have ht := rank_height_step hy
  have hl : 2*y ≤ b → shortcut y ≤ 2*y → rankHeight (shortcut y) ≤ rankHeight b :=
    fun h₁ h₂ => rank_height_mono (h₂.trans h₁)
  have hu : b ≤ shortcut y → rankHeight b ≤ rankHeight (shortcut y) :=
    fun h => rank_height_mono h
  split_ifs <;> omega

/-- Occupation of the low odd half-line is bounded in terms of the
    actual low even faults, even after many returns from above. -/
theorem rank_cap_sum {x : ℕ} (hx : 0 < x) (b n : ℕ) :
    ((range n).filter fun i => shortcut^[i] x % 2 = 1 ∧ 2*shortcut^[i] x ≤ b).card ≤
    rankHeight b +
      2*((range n).filter fun i => shortcut^[i] x % 2 = 0 ∧ shortcut^[i] x < 2*b).card := by
  let H (i : ℕ) := min (rankHeight (shortcut^[i] x)) (rankHeight b)
  have h (l : ℕ) :
      ((range l).filter fun i => shortcut^[i] x % 2 = 1 ∧ 2*shortcut^[i] x ≤ b).card ≤
      H l + 2*((range l).filter fun i => shortcut^[i] x % 2 = 0 ∧ shortcut^[i] x < 2*b).card := by
    induction l with
    | zero => simp
    | succ i ih =>
      have he := rank_cap_step (b := b) (shortcut_pos_iterate hx i)
      simp only [H,card_filter, sum_range_succ,iterate_succ_apply'] at ih ⊢
      omega
  exact (h n).trans (Nat.add_le_add_right (min_le_right _ _) _)

end FormalDerivativeCollatz.Coupling
