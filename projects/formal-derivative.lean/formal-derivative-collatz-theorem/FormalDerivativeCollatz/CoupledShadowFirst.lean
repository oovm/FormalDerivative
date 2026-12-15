import FormalDerivativeCollatz.CoupledShadowSpacing

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- One additional odd input can only be the direct odd predecessor. -/
theorem ShadowSharp.one_extra {n t c v s : ℕ} (hs : ShadowSharp n t c) (hv : v < n)
    (he : shortcut^[s] v = shortcut^[t] n) (hr : oddSteps s v ≤ oddSteps t n+1) :
    s = t+1 ∧ v%2 = 1 ∧ shortcut v = n ∧ 3*v+1 = 2*n := by
  have ht : oddSteps s v = oddSteps t n+1 := by
    have hh : oddSteps t n < oddSteps s v := lt_of_not_ge fun h => hv.not_ge (hs.minimum he h)
    omega
  induction s generalizing v with
  | zero => simp [oddSteps] at ht
  | succ s ih =>
    rw [iterate_succ_apply] at he
    rw [oddSteps_head] at ht
    have ho : v%2 = 1 := by
      by_contra! h
      have hh : v%2 = 0 := by omega
      have hh' : shortcut v < n := by simp [shortcut,hh]; omega
      have hz : oddSteps s (shortcut v) = oddSteps t n+1 := by omega
      obtain ⟨_,ho',he',_⟩ := ih hh' he hz.le hz
      have hm := twice_shortcut (shortcut v)
      rw [ho',pow_one] at hm
      have hy := twice_shortcut v
      rw [hh,pow_zero,one_mul] at hy
      omega
    have hx := twice_shortcut v
    rw [ho,pow_one] at hx
    obtain ⟨hm,hl⟩ := hs.first_gap (by omega) he (by omega) (by omega)
    exact ⟨by omega,ho,hm,by omega⟩

end FormalDerivativeCollatz.Coupling
