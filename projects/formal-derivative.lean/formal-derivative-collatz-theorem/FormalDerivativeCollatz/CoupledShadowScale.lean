import FormalDerivativeCollatz.CoupledShadowLift

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Separation in elapsed time at fixed odd count. Keep the companion
until the last comparison so that the integer factor of two is not lost. -/
theorem ShadowSharp.scale {n t c v s d : ℕ} (hs : ShadowSharp n t c)
    (he : shortcut^[s] v = shortcut^[t] n) (hr : oddSteps s v = oddSteps t n)
    (ha : 2^s*(shortcut^[s] v+c) = 3^oddSteps s v*(v+d))
    (hw : 8^oddSteps s v*shadowWeight d ≤ 4^s*shadowWeight c) :
    n*d ≤ 5*v := by
  obtain ⟨_,_,hq⟩ := hs
  rw [he,hr] at ha
  rw [hr] at hw
  let r := oddSteps t n
  let z := shortcut^[t] n
  have hm : (n+5)^2*d^2 ≤ 25*(v+d)^2 := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 8^r*9^r)
    calc
      _ = (n+5)^2*9^r*(8^r*d^2) := by ring
      _ ≤ (n+5)^2*9^r*(4^s*shadowWeight c) := Nat.mul_le_mul_left _
        ((Nat.mul_le_mul_left _ (show d^2 ≤ shadowWeight d from Nat.le_add_right _ _)).trans hw)
      _ = 4^s*((n+5)^2*9^r*shadowWeight c) := by ring
      _ = 4^s*(25*(z+c)^2*8^r) := by unfold r z; rw [← hq]
      _ = 8^r*25*(2^s*(z+c))^2 := by rw [mul_pow (2^s),← pow_mul, mul_comm s 2,pow_mul]; ring
      _ = 8^r*25*(3^r*(v+d))^2 := by unfold z r; rw [ha]
      _ = _ := by rw [mul_pow (3^r),← pow_mul,mul_comm r 2,pow_mul]; ring
  have hh : ((n+5)*d)^2 ≤ (5*(v+d))^2 := by rw [mul_pow,mul_pow]; exact hm
  have hl : (n+5)*d ≤ 5*(v+d) := by nlinarith only [hh]
  nlinarith only [hl]

theorem ShadowSharp.transport {n t c : ℕ} (hs : ShadowSharp n t c) (hn : 0 < n) :
    2^t*(shortcut^[t] n+c) = 3^oddSteps t n*(n+5) ∧ shadowNext^[t] 5 = c := by
  obtain ⟨d,hd,ht,ha,hw⟩ := shadow_lift_path hs.1 hs.2.1
  have hl := hs.scale (s := t) (v := n) rfl rfl ha hw
  rw [mul_comm 5] at hl
  have he := (Nat.le_of_mul_le_mul_left hl hn).antisymm hd
  subst d
  exact ⟨ha,ht⟩

end FormalDerivativeCollatz.Coupling
