import FormalDerivativeCollatz.CoupledRootPhase

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- After the excess odd inputs, the remaining path has to start at
4n+2 or higher. The number and placement of even inputs are unrestricted. -/
theorem ShadowSharp.root_cut {n t c v s e : ℕ} (hs : ShadowSharp n t c)
    (hn : 3 ∣ n) (hv : v < n) (he : shortcut^[s] v = shortcut^[t] n)
    (hr : oddSteps s v = oddSteps t n+e) :
    ∃ p j : ℕ, s = p+(t+j) ∧ oddSteps p v = e ∧ e ≤ p ∧
      4*n+2 ≤ shortcut^[p] v ∧ (shortcut^[p] v = 4*n+2 → j = 2 ∧ 4 ≤ t) := by
  have hpos : 0 < e := by
    by_contra! h
    exact hv.not_ge (hs.minimum he (by omega))
  obtain ⟨p,l,rfl,hp,hpe,hw⟩ := cut_at_odd hpos (show e ≤ oddSteps s v by omega)
  rw [oddSteps_concat,hp] at hr
  rw [add_comm p,iterate_add_apply] at he
  obtain ⟨j,d,rfl,hd,ht,hq,_,hm⟩ := hs.spacing (by omega) he (by omega)
  have hu : d ≤ 5*2^j := by rw [mul_add] at hq; omega
  have hc := ht.trans (hs.transport (by omega)).2.symm
  refine ⟨p,j,rfl,hp,hpe,?_⟩
  by_cases hj : j ≤ 2
  · obtain ⟨rfl,rfl⟩ := root_phase hn hw hq hd hu hc hj
    have hh : shadowNext^[t+1] 9 = shadowNext^[t] 5 := by
      rw [iterate_succ_apply shadowNext (t+1),show shadowNext 18 = 9 by decide] at hc
      exact hc
    rw [show (2:ℕ)^2 = 4 by decide] at hq
    exact ⟨by omega,fun _ => ⟨rfl,(nine_delay t).mp hh⟩⟩
  · have h8 : 8 ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ j)
    have := (Nat.mul_le_mul_right n h8).trans hm
    exact ⟨by omega,by omega⟩

theorem ShadowSharp.root_lower {n t c v s e : ℕ} (hs : ShadowSharp n t c)
    (hn : 3 ∣ n) (hv : v < n) (he : shortcut^[s] v = shortcut^[t] n)
    (hr : oddSteps s v = oddSteps t n+e) :
    2^e*(4*n+3) ≤ 3^e*(v+1) ∧ 4 ≤ e := by
  obtain ⟨p,_,_,hp,_,hw,_⟩ := hs.root_cut hn hv he hr
  have ha := (surplus_growth p v).1
  rw [hp] at ha
  have hl := (Nat.mul_le_mul_left (2^e) (show 4*n+3 ≤ shortcut^[p] v+1 by omega)).trans ha
  refine ⟨hl,?_⟩
  have hh := hl.trans (Nat.mul_le_mul_left _ (show v+1 ≤ n by omega))
  by_contra! h
  interval_cases e <;> norm_num at hh <;> omega

end FormalDerivativeCollatz.Coupling
