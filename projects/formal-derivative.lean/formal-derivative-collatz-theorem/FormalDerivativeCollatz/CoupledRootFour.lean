import FormalDerivativeCollatz.CoupledRootThreshold

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- With just four extra odd inputs the lower bound forces a pure
initial run and fixes the lag. -/
theorem ShadowSharp.root_four {n t c v s : ℕ} (hs : ShadowSharp n t c)
    (hn : 3 ∣ n) (hv : v < n) (he : shortcut^[s] v = shortcut^[t] n)
    (hr : oddSteps s v ≤ oddSteps t n+4) :
    oddSteps s v = oddSteps t n+4 ∧ s = t+6 ∧ 4 ≤ t ∧
      81*(v+1) = 16*(4*n+3) := by
  have hh : oddSteps t n < oddSteps s v := lt_of_not_ge fun h => hv.not_ge (hs.minimum he h)
  obtain ⟨e,he'⟩ := Nat.exists_eq_add_of_le hh.le
  obtain ⟨_,h₄⟩ := hs.root_lower hn hv he he'
  have : e = 4 := by omega
  subst e
  obtain ⟨p,j,hq,hp,hpe,hw,ht⟩ := hs.root_cut hn hv he he'
  have ha := cut_endpoint_bound p v
  rw [hp] at ha
  have hp' : p = 4 := by
    by_contra! h
    obtain ⟨a,ha'⟩ := Nat.exists_eq_add_of_le (show 5 ≤ p by omega)
    have hpw : 2^p = 32*2^a := by rw [ha',pow_add]; rfl
    rw [hpw,show p-4 = a+1 by omega,pow_succ 2 a,show (3:ℕ)^4 = 81 by decide,
      mul_comm 32,mul_assoc] at ha
    have h₁ := Nat.le_mul_of_pos_left v (Nat.two_pow_pos a)
    have h₂ := Nat.mul_le_mul_left (2^a) (show 32*(4*n+3) ≤ 32*(shortcut^[p] v+1) by omega)
    have h₃ := Nat.mul_lt_mul_of_pos_left hv (Nat.two_pow_pos a)
    rw [mul_left_comm (2^a) 32,mul_add (2^a),mul_left_comm (2^a) 4] at h₂
    have := Nat.two_pow_pos a
    have h₄ := Nat.mul_le_mul_left (2^a) (show 3 ≤ n by omega)
    rw [mul_comm _ 3] at h₄
    omega
  subst p
  have hh' := odd_arrival_scale hp (rfl : shortcut^[4] v = shortcut^[4] v)
  rw [show (2:ℕ)^4 = 16 by decide,show (3:ℕ)^4 = 81 by decide] at hh'
  have h₃ : shortcut^[4] v = 4*n+2 := by
    rw [hq,oddSteps_concat,hp] at he'
    rw [hq,add_comm 4,iterate_add_apply] at he
    obtain ⟨l,d,hl,hd,hc,hb,_,hm⟩ := hs.spacing (by omega) he (by omega)
    have hu : d ≤ 5*2^l := by rw [mul_add] at hb; omega
    have hz : l ≤ 2 := by
      by_contra! h
      have h8 : 8 ≤ 2^l := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ l)
      have := (Nat.mul_le_mul_right n h8).trans hm
      omega
    have hy : shortcut^[4] v % 3 = 2 := by omega
    rw [hl] at hc
    have hf := root_phase hn hy hb hd hu (hc.trans (hs.transport (by omega)).2.symm) hz
    rw [hf.1,hf.2,show (2:ℕ)^2 = 4 by decide] at hb
    omega
  have := ht h₃
  exact ⟨he',by omega,this.2,by omega⟩

end FormalDerivativeCollatz.Coupling
