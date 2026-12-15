import FormalDerivativeCollatz.CoupledShadowFirst

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem surplus_cut {s v e : ℕ} (h : e ≤ oddSteps s v) :
    ∃ p l : ℕ, s = p+l ∧ oddSteps p v = e ∧ e ≤ p := by
  induction s with
  | zero =>
    simp [oddSteps] at h
    exact ⟨0,0,rfl,by simp [oddSteps,h],by omega⟩
  | succ s ih =>
    by_cases h' : e ≤ oddSteps s v
    · obtain ⟨p,l,hl,hp,hq⟩ := ih h'
      exact ⟨p,l+1,by omega,hp,hq⟩
    have hh : oddSteps s v ≤ s := by
      clear h h' ih
      induction s with
      | zero => rfl
      | succ j hj => rw [oddSteps_succ]; omega
    rw [oddSteps_succ] at h
    exact ⟨s+1,0,rfl,by rw [oddSteps_succ]; omega,by omega⟩

theorem surplus_growth (p v : ℕ) :
    2^oddSteps p v*(shortcut^[p] v+1) ≤ 3^oddSteps p v*(v+1) ∧
    2^p*shortcut^[p] v ≤ 4^oddSteps p v*v := by
  induction p with
  | zero => simp [oddSteps]
  | succ p ih =>
    obtain ⟨ha,hb⟩ := ih
    let y := shortcut^[p] v
    rw [oddSteps_succ,iterate_succ_apply',pow_succ 2 p,mul_assoc]
    rcases Nat.mod_two_eq_zero_or_one (shortcut^[p] v) with h|h
    · have he : 2*shortcut y = y := by
        unfold y
        rw [twice_shortcut,h,pow_zero,one_mul,add_zero]
      rw [h,add_zero]
      exact ⟨(Nat.mul_le_mul_left _ (show shortcut y+1 ≤ y+1 by omega)).trans ha,by rw [he]; exact hb⟩
    · have he : 2*shortcut y = 3*y+1 := by unfold y; rw [twice_shortcut,h,pow_one]
      have hp : 0 < y := by unfold y; omega
      rw [h,pow_succ 2,pow_succ' 3,pow_succ' 4,mul_assoc,mul_assoc 3,mul_assoc 4]
      constructor
      · rw [show 2*(shortcut y+1) = 3*(y+1) by omega,mul_left_comm]
        exact Nat.mul_le_mul_left _ ha
      · apply le_trans (Nat.mul_le_mul_left (2^p) (show 2*shortcut y ≤ 4*y by omega))
        rw [mul_left_comm]; exact Nat.mul_le_mul_left _ hb

end FormalDerivativeCollatz.Coupling
