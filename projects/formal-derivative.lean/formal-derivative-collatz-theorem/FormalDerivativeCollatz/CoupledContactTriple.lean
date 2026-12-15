import FormalDerivativeCollatz.CoupledContactTree
import FormalDerivativeCollatz.RationalSpectrum

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem inverse_multiple_three {z : ℕ} (hz : z%3 ≠ 0) :
    ∃ w : ℕ, 3 ∣ w ∧ 2^7*(z-1) ≤ 3*(w-1) ∧ 3*w ≤ 2^7*z ∧ shortcut^[7] w = z := by
  have hm : z%9 = 1 ∨ z%9 = 2 ∨ z%9 = 4 ∨ z%9 = 5 ∨ z%9 = 7 ∨ z%9 = 8 := by omega
  obtain ⟨e,x,h₁,h₂,hx,h₃,he⟩ : ∃ e x : ℕ, 2 ≤ e ∧ e ≤ 7 ∧ x%2=1 ∧ 3 ∣ x ∧
      2^e*z = 3*x+1 := by
    rcases hm with hm|hm|hm|hm|hm|hm
    · exact ⟨6,(64*z-1)/3,by omega⟩
    · exact ⟨5,(32*z-1)/3,by omega⟩
    · exact ⟨4,(16*z-1)/3,by omega⟩
    · exact ⟨7,(128*z-1)/3,by omega⟩
    · exact ⟨2,(4*z-1)/3,by omega⟩
    · exact ⟨3,(8*z-1)/3,by omega⟩
  have ht : 2^7*z = 3*(2^(7-e)*x)+2^(7-e) := by
    calc
      _ = 2^(7-e)*(2^e*z) := by rw [← mul_assoc,← pow_add,Nat.sub_add_cancel h₂]
      _ = _ := by rw [he]; ring
  have hu := Nat.pow_le_pow_right (by decide : 0 < 2) (show 7-e ≤ 5 by omega)
  refine ⟨2^(7-e)*x,dvd_mul_of_dvd_right h₃ _,by omega,?_,?_⟩
  · rw [ht]
    exact Nat.le_add_right _ _
  have hs : shortcut x = 2^(e-1)*z := by
    have ht' : 2^(e-1)*z*2 = 3*x+1 := by
      rw [mul_right_comm,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ e),he]
    simp only [shortcut,hx,ite_false,Nat.one_ne_zero]
    omega
  have hj : ∀ t : ℕ, t = (e-1+1)+(7-e) →
      shortcut^[t] (2^(7-e)*x) = z := by
    rintro _ rfl
    rw [iterate_add_apply,shortcut_even_run,iterate_succ_apply,hs,shortcut_even_run]
  exact hj 7 (by omega)

theorem triple_no_early_meeting {A u w l m : ℕ} (hA : 1 ≤ A)
    (he : u+1 = 2^A*w) (hw : 3 ∣ w) (hm : m ≤ A) :
    shortcut^[l] u ≠ shortcut^[m] (u+1) := by
  have h₁ : u%2 = 1 := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : A ≠ 0)
    rw [pow_succ',mul_assoc] at he
    omega
  have h₂ : shortcut^[l] u % 3 ≠ 0 := by
    cases l with
    | zero =>
      have : 3 ∣ u+1 := by rw [he]; exact dvd_mul_of_dvd_right hw _
      rw [iterate_zero_apply]
      omega
    | succ j =>
      apply shortcut_unit_of_odd_step
      rw [oddSteps_head]
      omega
  have hr : shortcut^[m] (u+1) = 2^(A-m)*w := by
    rw [he,← shortcut_even_run m (2^(A-m)*w),← mul_assoc,← pow_add,Nat.add_sub_of_le hm]
  intro h
  rw [h,hr] at h₂
  exact h₂ (Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hw _))

end FormalDerivativeCollatz.Coupling
