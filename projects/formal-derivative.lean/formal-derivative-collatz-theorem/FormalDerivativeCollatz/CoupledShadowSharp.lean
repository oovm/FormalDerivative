import FormalDerivativeCollatz.CoupledShadowComparison

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Equality for the main trajectory, measured against the negative
cycle -5, -7, -10. The ternary divisibility is retained independently. -/
def ShadowSharp (n t c : ℕ) : Prop :=
  5 ≤ c ∧ 3^oddSteps t n ∣ shortcut^[t] n+c ∧
    25*(shortcut^[t] n+c)^2*8^oddSteps t n = (n+5)^2*9^oddSteps t n*shadowWeight c

theorem ShadowSharp.start (n : ℕ) : ShadowSharp n 0 5 := by
  simp [ShadowSharp,oddSteps,shadowWeight,mul_comm]

theorem ShadowSharp.odd {n t c d : ℕ} (hh : ShadowSharp n t c) (hd : 5 ≤ d)
    (hm : 2*d+1 = 3*c) (hw : shadowWeight d = 2*shadowWeight c)
    (ho : shortcut^[t] n % 2 = 1) : ShadowSharp n (t+1) d := by
  obtain ⟨_,h₃,hq⟩ := hh
  have he : 2*(shortcut^[t+1] n+d) = 3*(shortcut^[t] n+c) := by
    have h := twice_shortcut (shortcut^[t] n)
    rw [ho,pow_one] at h
    rw [iterate_succ_apply']
    omega
  unfold ShadowSharp
  rw [oddSteps_succ,ho,pow_succ' 3,pow_succ 8,pow_succ 9,hw]
  refine ⟨hd,?_,?_⟩
  · apply (show Nat.Coprime (3*3^oddSteps t n) 2 by
      rw [← pow_succ']; exact (by decide : Nat.Coprime 3 2).pow_left _).dvd_of_dvd_mul_left
    rw [he]
    exact Nat.mul_dvd_mul_left _ h₃
  · calc
      _ = 2*(25*(2*(shortcut^[t+1] n+d))^2*8^oddSteps t n) := by ring
      _ = 18*(25*(shortcut^[t] n+c)^2*8^oddSteps t n) := by rw [he]; ring
      _ = _ := by rw [hq]; ring

theorem ShadowSharp.even {n t : ℕ} (hh : ShadowSharp n t 10)
    (ho : shortcut^[t] n % 2 = 0) : ShadowSharp n (t+1) 5 := by
  obtain ⟨_,h₃,hq⟩ := hh
  have he : 2*(shortcut^[t+1] n+5) = shortcut^[t] n+10 := by
    have h := twice_shortcut (shortcut^[t] n)
    rw [ho,pow_zero,one_mul] at h
    rw [iterate_succ_apply']
    omega
  rw [← he] at h₃ hq
  unfold ShadowSharp
  rw [oddSteps_succ,ho,add_zero]
  refine ⟨by decide,((by decide : Nat.Coprime 3 2).pow_left _).dvd_of_dvd_mul_left h₃,?_⟩
  rw [show shadowWeight 10 = 100 by decide,mul_pow] at hq
  rw [show shadowWeight 5 = 25 by decide]
  nlinarith only [hq]

end FormalDerivativeCollatz.Coupling
