import FormalDerivativeCollatz.CoupledSlopeProducts

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem SlopeOptimal.all_odd_bound {y a t : ℕ} (hy : SlopeOptimal y)
    (hd : 3^a ∣ shortcut^[t] y + 1) :
    3^a * 2^t ≤ 3^oddSteps t y * 2^a := by
  cases a with
  | zero =>
    have h := hy.products (s := 0) (t := t) (shortcut_pos_iterate hy.1 t) rfl
    simpa [oddSteps] using h
  | succ k =>
    obtain ⟨v, hv, ho, he⟩ := (all_odd_source_iff k _).mpr hd
    simpa only [ho] using hy.products hv he

theorem SlopeOptimal.root_bound {y E t : ℕ} (hy : SlopeOptimal y) (he : 4 ≤ E)
    (hd : 3^(E+3) ∣ 64*shortcut^[t] y - 11) :
    3^(E+3) * 2^t ≤ 3^oddSteps t y * 2^(E+6) := by
  obtain ⟨w, hw⟩ := hd
  obtain ⟨hv, _, hm, ho, _⟩ := target_root_minimum (shortcut_pos_iterate hy.1 t) he hw
  simpa only [ho] using hy.products hv hm

/-- Realize a specified strength of the detour at step four, while
keeping an independently specified number of full 110 turns. -/
theorem root_shadow_parameters (E k B : ℕ) :
    ∃ n w : ℕ, B < n ∧ 8^k ∣ n+5 ∧ 4*n+3 = 3^E*w := by
  obtain ⟨w, hw, _, d, hd⟩ := source_congruence E (3*k+2) 17 (4*B+3)
  rw [pow_add, pow_mul, show (2:ℕ)^3 = 8 by decide, show (2:ℕ)^2 = 4 by decide,
    mul_right_comm _ 4 d] at hd
  have := Nat.le_mul_of_pos_left w (by positivity : 0 < 3^E)
  exact ⟨8^k*d-5, w, by omega, ⟨d, by omega⟩, by omega⟩

end FormalDerivativeCollatz.Coupling
