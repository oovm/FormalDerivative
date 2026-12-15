import FormalDerivativeCollatz.CoupledShadowFresh

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The first genuine detour gives a weaker height test than an earlier
predecessor of the main point. This is specific to the two-extra class. -/
theorem fresh_two_dominated {n t c v s : ℕ} (hs : ShadowSharp n t c)
    (ht : 0 < t) (hv : v < n) (hm : FreshMeeting n t v s)
    (hr : oddSteps s v ≤ oddSteps t n+2) :
    ∃ u : ℕ, 0 < u ∧ u < v ∧ shortcut u = n ∧ 3*u+1 = 2*n := by
  obtain ⟨_,_,_,d,rfl,rfl⟩ := fresh_two_necessary hs ht hv hm hr
  exact ⟨71+96*d,by omega,by omega,by rw [shortcut]; split <;> omega,by omega⟩

theorem LeastMiss.no_fresh_two {x k t v s : ℕ} (hx : LeastMiss x)
    (hd : 8^k ∣ x+5) (ht : t ≤ 3*k) (ht' : 0 < t) (hv : v < x)
    (hm : FreshMeeting x t v s) (hr : oddSteps s v ≤ oddSteps t x+2) : False := by
  obtain ⟨_,_,hs⟩ := shadow_prefix hd ht
  obtain ⟨u,hu,hl,he,_⟩ := fresh_two_dominated hs ht' hv hm hr
  exact (hl.trans hv).not_ge (hx.common_floor (s := 1) (j := 0) hu he)

theorem LeastMiss.fresh_two_previous {x i : ℕ} (hx : LeastMiss x)
    (h : shortcut^[i] x % 144 = 107) :
    3*x+1 ≤ 2*shortcut^[i] x ∧ 9*x+1 < 8*shortcut^[i] x := by
  let d := shortcut^[i] x / 144
  have he : shortcut^[i] x = 107+144*d := by
    have hh := Nat.mod_add_div (shortcut^[i] x) 144
    rw [h] at hh
    exact hh.symm
  have hu : shortcut^[1] (71+96*d) = shortcut^[i] x := by
    rw [iterate_one,he,shortcut]; split <;> omega
  have := hx.common_floor (by omega : 0 < 71+96*d) hu
  omega

end FormalDerivativeCollatz.Coupling
