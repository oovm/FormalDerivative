import FormalDerivativeCollatz.CoupledContactPairs

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {A h q u v R L : ℕ}

theorem BranchPoint.spacing (hu : BranchPoint A h q u) (hv : BranchPoint A h q v)
    (hA : 1 ≤ A) (hh : R.sqrt+3 ≤ h) (hr : 7*q+h+1 ≤ 9*R) (hlt : u < v) :
    u+1 < v ∧ v+1 ≤ 2^(9*R)*(v-(u+1)) ∧ 4*2^R.sqrt*(v+1-u) ≤ u := by
  have h₁ := hu.location.1
  have h₂ := hv.location.2
  obtain ⟨x,hx,_,_,_,_,_⟩ := hu
  obtain ⟨y,hy,_,_,_,hb,_⟩ := hv
  have ht := Nat.lt_of_mul_lt_mul_left
    (by omega : 2^A*x < 2^A*y)
  have hs := Nat.mul_le_mul_left (2^A) ht
  rw [Nat.mul_succ] at hs
  have hp : 2 ≤ (2:ℕ)^A := Nat.pow_le_pow_right (by decide : 0 < 2) hA
  have hd := Nat.mul_le_mul_left (2^(7*q+h)) (show 2^A ≤ 2*(v-(u+1)) by omega)
  have hw : y ≤ 2^(7*q+h) := by
    rw [pow_add]
    exact (Nat.le_mul_of_pos_left y (by positivity : 0 < 3^q)).trans hb
  refine ⟨by omega,?_,?_⟩
  · rw [hy]
    have ha := Nat.mul_le_mul_right (v-(u+1)) (Nat.pow_le_pow_right (by decide : 0 < 2) hr)
    rw [pow_succ] at ha
    exact (Nat.mul_le_mul_left _ hw).trans (by linarith only [ha,hd])
  · have he : 3^q*(v+1-u) ≤ 2^(A+7*q) := by
      rw [Nat.mul_sub]
      rw [Nat.mul_sub,Nat.mul_one] at h₁
      have hp' : 0 < (2:ℕ)^(A+7*q) := by positivity
      omega
    have hm : 4*2^R.sqrt ≤ (2:ℕ)^h-1 := by
      have he' := Nat.pow_le_pow_right (by decide : 0 < 2) hh
      rw [pow_add] at he'
      have : 0 < (2:ℕ)^R.sqrt := by positivity
      omega
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 3^q)
    rw [mul_left_comm]
    exact (Nat.mul_le_mul hm he).trans (by rwa [mul_comm])

theorem BranchPoint.no_contact (hu : BranchPoint A h q u) (hv : BranchPoint A h q v)
    (hA : 1 ≤ A) (hh : R.sqrt+3 ≤ h) (hr : 7*q+h+1 ≤ 9*R)
    (hp : 0 < u) (hlt : u < v) : ¬ HighContact R L u v := by
  obtain ⟨ha,hb,hc⟩ := hu.spacing hv hA hh hr hlt
  exact no_contact_of_gap (by omega) hp ha hb hc

end FormalDerivativeCollatz.Coupling
