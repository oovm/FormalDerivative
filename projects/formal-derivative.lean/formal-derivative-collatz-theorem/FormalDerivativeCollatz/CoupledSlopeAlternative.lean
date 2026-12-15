import FormalDerivativeCollatz.CoupledSlopeReturn

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem late_odd_input {x : ℕ} (hx : 0 < x) (N : ℕ) :
    ∃ t ≥ N, shortcut^[t] x % 2 = 1 := by
  by_contra! hh
  let u := shortcut^[N] x
  have hd : 2^u ∣ u := by
    apply prefix_even_divisor
    intro i _
    have h := hh (i+N) (by omega)
    rw [iterate_add_apply] at h
    change shortcut^[i] u % 2 = 0
    have hn : shortcut^[i] u % 2 ≠ 1 := h
    omega
  exact (Nat.lt_two_pow_self (n := u)).not_ge (Nat.le_of_dvd (shortcut_pos_iterate hx N) hd)

/-- The alternative at each odd visit has the opposite asymptotic gap
in the repeating case. No restriction is placed on the eventual cycle. -/
theorem repeat_odd_fork_gap {x : ℕ} (hx : 0 < x)
    (hi : ¬ Injective (fun r : ℕ => shortcut^[r] x)) (C : ℝ) :
    ∃ K : ℕ, ∀ t ≥ K, gain x t + C < bestGain (3*shortcut^[t] x+1) := by
  obtain ⟨K, hk⟩ := repeat_gain_decay hx hi (-C)
  refine ⟨K, fun t ht => ?_⟩
  have hp : 0 < 3*shortcut^[t] x+1 := by omega
  have hl := (bestGain_spec hp).2 _ 0 hp rfl
  rw [gain_zero] at hl
  linarith [hk t ht]

theorem escape_iff_odd_fork {x : ℕ} (hx : 0 < x) :
    Injective (fun r : ℕ => shortcut^[r] x) ↔
      ∃ K : ℕ, ∀ t ≥ K, shortcut^[t] x % 2 = 1 →
        bestGain (3*shortcut^[t] x+1) < gain x t := by
  constructor
  · intro hi
    simpa only [add_zero] using odd_fork_gap hx hi 0
  · rintro ⟨K, hk⟩
    by_contra hn
    obtain ⟨N, hh⟩ := repeat_odd_fork_gap hx hn 0
    obtain ⟨t, ht, ho⟩ := late_odd_input hx (max K N)
    have := hk t (by omega) ho
    linarith [hh t (by omega : N ≤ t)]

/-- For each start, the allowed loss can be arbitrary but must be fixed
before asking for arbitrarily late odd contacts. -/
theorem no_escape_iff_odd_fork :
    NoSummableEscape ↔ ∀ x : ℕ, 0 < x → ∃ C : ℝ, ∀ N : ℕ,
      ∃ t ≥ N, shortcut^[t] x % 2 = 1 ∧ ∃ v s : ℕ, 0 < v ∧
        shortcut^[s] v = 3*shortcut^[t] x+1 ∧ gain x t ≤ gain v s + C := by
  rw [no_escape_iff_no_slopeOptimal]
  constructor
  · intro hn x hx
    have hi : ¬ Injective (fun r : ℕ => shortcut^[r] x) := by
      intro hi
      obtain ⟨y, _, _, _, hy⟩ := escape_has_slopeOptimal hx hi
      exact hn ⟨y, hy⟩
    obtain ⟨K, hk⟩ := repeat_gain_decay hx hi 0
    refine ⟨0, fun N => ?_⟩
    obtain ⟨t, ht, ho⟩ := late_odd_input hx (max K N)
    refine ⟨t, by omega, ho, _, 0, Nat.succ_pos _, rfl, ?_⟩
    rw [gain_zero, add_zero]
    exact (hk t (by omega)).le
  · rintro hall ⟨x, hx⟩
    obtain ⟨C, hC⟩ := hall x hx.1
    obtain ⟨K, hk⟩ := odd_fork_gap hx.1 hx.injective C
    obtain ⟨t, ht, ho, v, s, hv, he, hl⟩ := hC K
    have hb := (bestGain_spec (Nat.succ_pos _)).2 v s hv he
    linarith [hk t ht ho]

end FormalDerivativeCollatz.Coupling
