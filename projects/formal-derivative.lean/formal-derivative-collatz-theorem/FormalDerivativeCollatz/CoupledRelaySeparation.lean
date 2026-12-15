import FormalDerivativeCollatz.CoupledRelayWindow

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- At any high meeting of nearby times, both signed differences are prescribed. -/
theorem grid_clocks {n R q r u v x y l m : ℕ}
    (hr : 1 ≤ R) (hn : 32^(512*R) ≤ n) (hq : q ≤ R) (hs : r ≤ R)
    (hu : PhaseCut n q (gridTime R q) u) (hv : PhaseCut n r (gridTime R r) v)
    (hx : x = u ∨ x = u+1) (hy : y = v ∨ y = v+1)
    (hl : GridWindow R x l) (hm : GridWindow R y m) (hd : l-m+(m-l) ≤ 7*R)
    (he : shortcut^[l] x = shortcut^[m] y) :
    l + gridTime R r = m + gridTime R q ∧ oddSteps l x + r = oddSteps m y + q := by
  have hp := lt_of_lt_of_le (by positivity) hn
  obtain ⟨hp₁,ha⟩ := hu.tag hp hx
  obtain ⟨hp₂,hb⟩ := hv.tag hp hy
  obtain ⟨hg,h3⟩ := grid_budget hr hn
  have ht := gridTime_bounds hq
  have ht' := gridTime_bounds hs
  exact label_meeting_of_error hp₁ hp₂ he ha hb (hl.error hp₁) (hm.error hp₂)
    (formGap_integer (9*R)) hg h3 (by omega)

theorem grid_separation {n R q r u v x y l m : ℕ}
    (hr : 1 ≤ R) (hn : 32^(512*R) ≤ n) (hq : q ≤ R) (hs : r ≤ R)
    (hu : PhaseCut n q (gridTime R q) u) (hv : PhaseCut n r (gridTime R r) v)
    (hx : x = u ∨ x = u+1) (hy : y = v ∨ y = v+1)
    (hl : GridWindow R x l) (hm : GridWindow R y m) (hd : l-m+(m-l) < r-q)
    (he : shortcut^[l] x = shortcut^[m] y) : False := by
  have ht := (grid_clocks hr hn hq hs hu hv hx hy hl hm (by omega) he).1
  have ht' := gridTime_step R q (r-q)
  rw [Nat.add_sub_of_le (by omega : q ≤ r)] at ht'
  omega

theorem grid_first_clocks {n R q r u v x y l m : ℕ}
    (hr : 1 ≤ R) (hn : 32^(512*R) ≤ n) (hq : q ≤ R) (hs : r ≤ R)
    (hu : PhaseCut n q (gridTime R q) u) (hv : PhaseCut n r (gridTime R r) v)
    (hx : x = u ∨ x = u+1) (hy : y = v ∨ y = v+1)
    (hl : AboveUntil x (32^(1024*R)) l) (hm : AboveUntil y (32^(1024*R)) m)
    (hd : l-m+(m-l) ≤ 7*R) (he : shortcut^[l] x = shortcut^[m] y)
    (hf : ∀ a ≤ l, ∀ b ≤ m, shortcut^[a] x = shortcut^[b] y → l+m ≤ a+b) :
    l + gridTime R r = m + gridTime R q ∧ oddSteps l x + r = oddSteps m y + q := by
  obtain ⟨hi,hj⟩ := meet_no_cycle_needed he hf
  exact grid_clocks hr hn hq hs hu hv hx hy
    (GridWindow.of_simple hl hi) (GridWindow.of_simple hm hj) hd he

end FormalDerivativeCollatz.Coupling
