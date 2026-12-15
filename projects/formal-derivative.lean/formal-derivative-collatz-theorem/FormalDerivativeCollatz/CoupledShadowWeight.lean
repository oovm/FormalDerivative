import FormalDerivativeCollatz.CoupledRunCylinder

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- A correction at 7 makes the comparison exact around 5, 7, 10.
The argument is the absolute value of a negative companion. -/
def shadowWeight (c : ℕ) : ℕ := c^2 + if c = 7 then 1 else 0

theorem shadow_even (c : ℕ) : shadowWeight (2*c) ≤ 4*shadowWeight c := by
  unfold shadowWeight
  rw [ite_eq_right (by omega : 2*c ≠ 7)]
  split <;> nlinarith

theorem shadow_odd {c d : ℕ} (hc : 5 ≤ c) (he : 3*d = 2*c+1) :
    5 ≤ d ∧ 2*shadowWeight d ≤ shadowWeight c := by
  have hd : 5 ≤ d := by omega
  refine ⟨hd,?_⟩
  by_cases h : d = 5
  · rw [h,show c = 7 by omega]
    decide
  by_cases h' : d = 7
  · rw [h',show c = 10 by omega]
    decide
  have hh : 9 ≤ d := by omega
  unfold shadowWeight
  rw [ite_eq_right h',ite_eq_right (by omega : c ≠ 7)]
  nlinarith [congrArg (fun t : ℕ => t^2) he, Nat.mul_le_mul hh hh]

theorem shadow_origin {c : ℕ} (hc : 5 ≤ c) (v : ℕ) :
    25*(v+c)^2 ≤ (v+5)^2*shadowWeight c := by
  have he : 5*(v+c) ≤ (v+5)*c := by nlinarith
  have h := Nat.pow_le_pow_left he 2
  rw [mul_pow,mul_pow] at h
  exact h.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))

/-- A matching ternary digit forces a genuine integral companion at the previous step. -/
theorem shadow_back {c y r : ℕ} (hc : 5 ≤ c) (hy : y%2 = 1)
    (hd : 3^(r+1) ∣ shortcut y+c) :
    ∃ d : ℕ, 5 ≤ d ∧ 3*d = 2*c+1 ∧ 3^r ∣ y+d ∧
      2*(shortcut y+c) = 3*(y+d) ∧ 2*shadowWeight d ≤ shadowWeight c := by
  have he := twice_shortcut y
  rw [hy,pow_one] at he
  have h3 : 3 ∣ shortcut y+c := (dvd_pow_self 3 (by omega : r+1 ≠ 0)).trans hd
  obtain ⟨d,hd'⟩ : 3 ∣ 2*c+1 := by omega
  obtain ⟨hp,hw⟩ := shadow_odd hc hd'.symm
  have ht : 2*(shortcut y+c) = 3*(y+d) := by omega
  refine ⟨d,hp,hd'.symm,?_,ht,hw⟩
  rw [pow_succ'] at hd
  exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3)
    (show 3*3^r ∣ 3*(y+d) by rw [← ht]; exact dvd_mul_of_dvd_right hd _)

end FormalDerivativeCollatz.Coupling
