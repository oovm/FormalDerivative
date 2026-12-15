import FormalDerivativeCollatz.CoupledShadowPhase

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Below the two-extra threshold, avoiding the original start forces
the initial negative companion to be nine. -/
theorem ShadowSharp.two_extra {n t c v s : ℕ} (hs : ShadowSharp n t c)
    (hv : v < n) (he : shortcut^[s] v = shortcut^[t] n)
    (hr : oddSteps s v ≤ oddSteps t n+2) (hn : ∀ i ≤ s, shortcut^[i] v ≠ n) :
    s = t+3 ∧ oddSteps s v = oddSteps t n+2 ∧ 9*v+1 = 8*n ∧
    (∀ i ≤ t, shortcut^[3+i] v = shortcut^[i] n ↔ shadowNext^[i+1] 9 = shadowNext^[i] 5) := by
  have hh : oddSteps s v = oddSteps t n+2 := by
    by_contra! h
    obtain ⟨h₁,_,h₂,_⟩ := hs.one_extra hv he (by omega)
    exact hn 1 (by omega) h₂
  obtain ⟨p,j,d,hq,hp,hpe,hj,hl,hd,hu,hw,hc,ha⟩ := hs.alignment hv he hh
  have hm : shadowNext^[j] d ≠ 5 := by
    intro hm
    exact hn (p+j) (by omega) (by simpa using (ha 0 (by omega)).mpr (by simpa using hm))
  have hf := five_late hc hm
  have hj' : j = 1 := by
    have h₁ : 2+j < 4 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by
      exact hj.trans (by decide : (3:ℕ)^2 < 2^4))
    by_contra! hn'
    have : j = 0 := by omega
    rw [this,pow_zero] at hu
    exact hf (Or.inl (by omega))
  have hp' : p = 2 := by omega
  subst j p
  have hd' : d = 9 := by
    have hx := five_floor (d := shadowNext d) (t := t) (by
      rw [← iterate_succ_apply,hc]
      exact five_iterate (Or.inl rfl) _)
    unfold InFive at hf
    norm_num at hu
    unfold shadowNext at hx
    split at hx <;> omega
  subst d
  have ho : 4*shortcut^[2] v+4 = 9*(v+1) := by
    have := odd_arrival_scale hp (rfl : shortcut^[2] v = shortcut^[2] v)
    rw [show (2:ℕ)^2 = 4 by decide,show (3:ℕ)^2 = 9 by decide,mul_add,mul_one] at this
    exact this
  exact ⟨by omega,hh,by rw [pow_one] at hw; omega,ha⟩

end FormalDerivativeCollatz.Coupling
