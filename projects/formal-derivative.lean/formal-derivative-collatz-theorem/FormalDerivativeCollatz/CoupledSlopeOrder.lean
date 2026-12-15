import FormalDerivativeCollatz.CoupledRootPrevious

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Real

/-- Logarithm of the derivative with the actual branch word held fixed. -/
noncomputable def gain (n t : ℕ) : ℝ :=
  (oddSteps t n : ℝ) * log 3 - (t : ℝ) * log 2

theorem gain_zero (n : ℕ) : gain n 0 = 0 := by simp [gain, oddSteps]

theorem gain_add (n s t : ℕ) :
    gain n (s+t) = gain n s + gain (shortcut^[s] n) t := by
  unfold gain
  rw [oddSteps_concat, Nat.cast_add, Nat.cast_add]
  ring

theorem clockForm_eq_gain (x y t s : ℕ) :
    clockForm x y t s = gain y s - gain x t := by
  unfold clockForm gain
  ring

/-- Compose two meetings. The two visits to the intermediate orbit can
occur in either order. Its common continuation cancels exactly. -/
theorem gain_meet_comp {x y v t s a b : ℕ} (h : shortcut^[t] x = shortcut^[s] y)
    (k : shortcut^[a] y = shortcut^[b] v) :
    shortcut^[t+a] x = shortcut^[b+s] v ∧
    gain v (b+s) - gain x (t+a) = (gain v b - gain y a) + (gain y s - gain x t) := by
  constructor
  · rw [add_comm t, add_comm b, iterate_add_apply, iterate_add_apply, h, ← k,
      ← iterate_add_apply, ← iterate_add_apply, add_comm a s]
  · rw [gain_add, gain_add, h, ← k]
    have hs := gain_add y a s
    rw [add_comm a s, gain_add y s a] at hs
    linarith

/-- With an injective reference orbit, the relative gain does not depend
on the clocks used to witness the meeting. -/
theorem gain_meet_unique {x y t s i j : ℕ} (hi : Injective (fun r : ℕ => shortcut^[r] x))
    (h : shortcut^[t] x = shortcut^[s] y) (k : shortcut^[i] x = shortcut^[j] y) :
    gain y s - gain x t = gain y j - gain x i := by
  obtain ⟨he, hd⟩ := gain_meet_comp h k.symm
  have hh : t+j = i+s := hi he
  rw [hh, sub_self] at hd
  linarith

end FormalDerivativeCollatz.Coupling
