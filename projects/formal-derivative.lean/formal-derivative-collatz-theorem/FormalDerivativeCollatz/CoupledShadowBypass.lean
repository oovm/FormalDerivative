import FormalDerivativeCollatz.CoupledShadowLinear

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The only common value of the two finite segments occurs at their
endpoints, even if the two earlier indices can be chosen independently. -/
def FreshMeeting (n t v s : ℕ) : Prop :=
  shortcut^[s] v = shortcut^[t] n ∧
    ∀ i ≤ t, ∀ a ≤ s, shortcut^[a] v = shortcut^[i] n → i = t ∧ a = s

theorem nine_delay (i : ℕ) : shadowNext^[i+1] 9 = shadowNext^[i] 5 ↔ 4 ≤ i := by
  by_cases hi : 4 ≤ i
  · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [show 4+a+1 = a+5 by omega,add_comm 4 a,iterate_add_apply,iterate_add_apply,
      show shadowNext^[5] 9 = shadowNext^[4] 5 by decide]
    simp
  · have : i < 4 := by omega
    interval_cases i <;> decide

theorem fresh_two_necessary {n t c v s : ℕ} (hs : ShadowSharp n t c)
    (ht : 0 < t) (hv : v < n) (hm : FreshMeeting n t v s)
    (hr : oddSteps s v ≤ oddSteps t n+2) :
    t = 4 ∧ s = 7 ∧ oddSteps s v = oddSteps t n+2 ∧
      ∃ d : ℕ, n = 107+144*d ∧ v = 95+128*d := by
  have hn : ∀ i ≤ s, shortcut^[i] v ≠ n := by
    intro i hi hh
    have := (hm.2 0 (by omega) i hi hh).1
    omega
  obtain ⟨hl,ho,hv',ha⟩ := hs.two_extra hv hm.1 hr hn
  have ht' : 4 ≤ t := (nine_delay t).mp ((ha t le_rfl).mp (by rw [add_comm,← hl]; exact hm.1))
  have h4 := (ha 4 ht').mpr ((nine_delay 4).mpr le_rfl)
  have h₄ := (hm.2 4 ht' 7 (by omega) h4).1
  have he := (hs.transport (by omega)).1
  have hd : 2^t ∣ n+5 := by
    apply (((by decide : Nat.Coprime 2 3).pow_left t).pow_right (oddSteps t n)).dvd_of_dvd_mul_left
    rw [← he]
    exact dvd_mul_right _ _
  have hb : 16 ∣ n+5 := (pow_dvd_pow 2 ht').trans hd
  refine ⟨by omega,by omega,ho,n/144,?_,?_⟩ <;> omega

end FormalDerivativeCollatz.Coupling
