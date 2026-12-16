import FormalDerivativeCollatz.CoupledBandDrift

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- A wrong input decision either starts outside the band or exits it.
    The upper edge is excluded and the lower edge is included. -/
theorem rank_error_exit (b y : ℕ) :
    rankInputError b y ≤ rankOutside b y + rankOutside b (shortcut y) := by
  have ht := twice_shortcut y
  unfold rankInputError rankOutside
  rcases Nat.mod_two_eq_zero_or_one y with he|he <;>
    rw [he] at ht ⊢ <;> norm_num at ht ⊢ <;> split_ifs <;> omega

/-- The two estimates have different endpoint terms. The terminal gap
    cannot be discarded without first controlling the final excursion. -/
theorem rank_gap_sum {x b : ℕ} (hx : 0 < x) (hb : 0 < b) (n : ℕ) :
    (∑ i ∈ range n, rankOutside b (shortcut^[i] x)) + rankGap b (shortcut^[n] x) ≤
      rankGap b x + 4*(∑ i ∈ range n, rankInputError b (shortcut^[i] x)) ∧
    (∑ i ∈ range n, rankOutside b (shortcut^[i] x)) + rankGap b x ≤
      rankGap b (shortcut^[n] x) + 4*(∑ i ∈ range n, rankOutputError b (shortcut^[i] x)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he := rank_gap_step hb (shortcut_pos_iterate hx n)
    simp only [sum_range_succ,iterate_succ_apply']
    omega

/-- On a prefix ending in the band, an output-rank cut makes at most
    eight times as many input mistakes as output faults. -/
theorem rank_output_to_input {x b n : ℕ} (hx : 0 < x) (hb : 0 < b)
    (hl : b ≤ shortcut^[n] x) (hu : shortcut^[n] x < 3*b) :
    (∑ i ∈ range n, rankInputError b (shortcut^[i] x)) ≤
      8*(∑ i ∈ range n, rankOutputError b (shortcut^[i] x)) := by
  have he := (rank_gap_sum hx hb n).2
  have h₁ : rankGap b (shortcut^[n] x) = 0 := by
    simp [rankGap, not_lt.mpr hl, not_le.mpr hu]
  have h₂ : rankOutside b (shortcut^[n] x) = 0 := by
    simp [rankOutside, not_lt.mpr hl, not_le.mpr hu]
  have ht (k : ℕ) :
      (∑ i ∈ range k, rankInputError b (shortcut^[i] x)) + rankOutside b x ≤
        2*(∑ i ∈ range k, rankOutside b (shortcut^[i] x)) + rankOutside b (shortcut^[k] x) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := rank_error_exit b (shortcut^[k] x)
      simp only [sum_range_succ,iterate_succ_apply']
      omega
  have := ht n
  omega

/-- A cycle has no cost at either endpoint. -/
theorem rank_closed_outside {x b n : ℕ} (hx : 0 < x) (hb : 0 < b)
    (he : shortcut^[n] x = x) :
    (∑ i ∈ range n, rankOutside b (shortcut^[i] x)) ≤
      4 * min (∑ i ∈ range n, rankInputError b (shortcut^[i] x))
        (∑ i ∈ range n, rankOutputError b (shortcut^[i] x)) := by
  have ht := rank_gap_sum hx hb n
  rw [he] at ht
  omega

end FormalDerivativeCollatz.Coupling
