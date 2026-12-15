import FormalDerivativeCollatz.CoupledSandwich
import FormalDerivativeCollatz.SubunitOffset
import FormalDerivativeCollatz.CrossingFamily

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- In the shifted middle coordinate a shortcut step grows by at most 3/2.
    On an odd input there is equality; on an even input it loses 2n+1. -/
theorem middle_envelope (n j : ℕ) :
    2^j * (shortcut^[j] n + 1) ≤ 3^j * (n+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h (x : ℕ) : 2 * (shortcut x + 1) ≤ 3 * (x+1) := by
      unfold shortcut
      split <;> omega
    rw [pow_succ,iterate_succ_apply',mul_assoc,pow_succ' 3, mul_assoc]
    apply (Nat.mul_le_mul_left (2^j) (h _)).trans
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left 3 ih

theorem side_envelope (v j : ℕ) :
    3^oddSteps j v * v ≤ 2^j * shortcut^[j] v := by
  rw [fine_affine]
  exact Nat.le_add_right _ _

/-- One extra odd step on the flanks already separates the sharp case by a factor three. -/
theorem sandwich_envelope {v : ℕ} (hv : 0 < v) (j : ℕ) :
    3^oddSteps j v * (shortcut^[j] (9*v-1) + 1) ≤ 3^(j+2) * shortcut^[j] v := by
  have h := middle_envelope (9*v-1) j
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 9*v),← mul_assoc,show 3^j*9 = 3^(j+2) by ring] at h
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^j)
  calc
    _ = 3^oddSteps j v * (2^j * (shortcut^[j] (9*v-1)+1)) := by ring
    _ ≤ 3^oddSteps j v * (3^(j+2) * v) := Nat.mul_le_mul_left _ h
    _ = 3^(j+2) * (3^oddSteps j v * v) := by ring
    _ ≤ 3^(j+2) * (2^j * shortcut^[j] v) := Nat.mul_le_mul_left _ (side_envelope v j)
    _ = _ := by ring

theorem shifted_odd_run {z w : ℕ} (j : ℕ) (he : z+1 = 2^j*w) :
    shortcut^[j] z + 1 = 3^j*w ∧ oddSteps j z = j := by
  induction j generalizing z w with
  | zero => simpa [oddSteps] using he
  | succ j ih =>
    rw [pow_succ',mul_assoc] at he
    have ho : z%2 = 1 := by omega
    have hs : shortcut z + 1 = 2^j * (3*w) := by
      rw [show 2^j * (3*w) = 3*(2^j*w) by ring]
      simp only [shortcut,ho,ite_false,Nat.one_ne_zero]
      omega
    obtain ⟨h,h'⟩ := ih hs
    rw [iterate_succ_apply,h,oddSteps_head,ho,h',pow_succ]
    exact ⟨by ring,by omega⟩

theorem joint_run {v w : ℕ} (j : ℕ) (he : v = 2^j*w) (hv : 0 < v) :
    shortcut^[j] v = w ∧ oddSteps j v = 0 ∧
    shortcut^[j] (9*v-1) + 1 = 3^(j+2)*w ∧ oddSteps j (9*v-1) = j := by
  have hs : 9*v-1+1 = 2^j*(9*w) := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ 9*v),he]; ring
  obtain ⟨h,h'⟩ := shifted_odd_run j hs
  refine ⟨by rw [he,shortcut_even_run],by rw [he,oddSteps_even_run],?_,h'⟩
  rw [h]; ring

theorem side_pure {v j : ℕ} (h : oddSteps j v = 0) :
    v = 2^j * shortcut^[j] v := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [oddSteps_succ] at h
    have ho : shortcut^[j] v % 2 = 0 := by omega
    rw [iterate_succ_apply',pow_succ,mul_assoc,twice_shortcut,ho,pow_zero,one_mul,add_zero]
    exact ih (by omega)

theorem sandwich_extreme {v j : ℕ} (hv : 0 < v) (hh : shortcut^[j] v = 1) :
    (v = 2^j ∧ shortcut^[j] (9*v-1)+1 = 3^(j+2)) ∨
    (v ≠ 2^j ∧ shortcut^[j] (9*v-1)+1 ≤ 3^(j+1)) := by
  by_cases he : v = 2^j
  · left
    have h := (joint_run (w := 1) j (by simpa using he) hv).2.2.1
    exact ⟨he,by simpa using h⟩
  have ho : 1 ≤ oddSteps j v := by
    by_contra! h
    have hs := side_pure (show oddSteps j v = 0 by omega)
    rw [hh,mul_one] at hs
    exact he hs
  have hu := sandwich_envelope hv j
  rw [hh,mul_one,pow_succ' 3 (j+1)] at hu
  have hl : 3 ≤ 3^oddSteps j v := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 3) ho
  exact .inr ⟨he,Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ hl).trans hu) (by decide)⟩

end FormalDerivativeCollatz.Coupling
