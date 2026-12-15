import FormalDerivativeCollatz.CoupledShadowClock

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- A fixed surplus bounds the initial negative companion and the full
time lag, independently of the starting height and of the meeting time. -/
theorem ShadowSharp.surplus {n t c v s e : ℕ} (hs : ShadowSharp n t c)
    (hv : v < n) (he : shortcut^[s] v = shortcut^[t] n)
    (hr : oddSteps s v = oddSteps t n+e) :
    ∃ p j d : ℕ, s = p+(t+j) ∧ oddSteps p v = e ∧ e ≤ p ∧
      2^(e+j) < 3^e ∧ p+j < 2*e ∧ 5 ≤ d ∧ d ≤ 5*2^j ∧
      shortcut^[p] v+d = 2^j*(n+5) ∧ shadowNext^[t+j] d = c ∧
      2^(t+j) ∣ shortcut^[p] v+d := by
  obtain ⟨p,l,rfl,hp,hpe⟩ := surplus_cut (show e ≤ oddSteps s v by omega)
  rw [oddSteps_concat,hp] at hr
  rw [add_comm p,iterate_add_apply] at he
  have hn : 0 < n := by omega
  obtain ⟨j,d,rfl,hd,ht,hq,hl,hm⟩ := hs.spacing hn he (by omega)
  have hw : d ≤ 5*2^j := by
    rw [mul_add] at hq
    omega
  obtain ⟨ha,hb⟩ := surplus_growth p v
  rw [hp] at ha hb
  have h₁ : 2^(e+j) < 3^e := by
    apply Nat.lt_of_mul_lt_mul_right (a := n)
    rw [pow_add,mul_assoc]
    exact (Nat.mul_lt_mul_of_pos_left (show 2^j*n < shortcut^[p] v+1 by omega)
      (by positivity : 0 < 2^e)).trans_le (ha.trans (Nat.mul_le_mul_left _ hv))
  have h₂ : p+j < 2*e := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    apply Nat.lt_of_mul_lt_mul_right (a := n)
    rw [pow_add,pow_mul,mul_assoc]
    exact ((Nat.mul_le_mul_left (2^p) hm).trans hb).trans_lt
      (Nat.mul_lt_mul_of_pos_left hv (by positivity))
  refine ⟨p,j,d,rfl,hp,hpe,h₁,h₂,hd,hw,hq,ht,?_⟩
  have hh := (hs.transport hn).1
  have h₃ : 2^t ∣ n+5 := by
    apply (((by decide : Nat.Coprime 2 3).pow_left t).pow_right (oddSteps t n)).dvd_of_dvd_mul_left
    rw [← hh]
    exact dvd_mul_right _ _
  rw [hq,pow_add,mul_comm (2^t)]
  exact Nat.mul_dvd_mul_left _ h₃

end FormalDerivativeCollatz.Coupling
