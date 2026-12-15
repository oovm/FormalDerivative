import FormalDerivativeCollatz.CoupledRootFresh

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Every target in this ternary class admits the sharp four-step
representation, without a supplementary binary condition on the target. -/
theorem root_decode {z E w : ℕ} (hz : 0 < z) (he : 4 ≤ E)
    (hw : 64*z-11 = 3^(E+3)*w) :
    ∃ n : ℕ, 16 ∣ n+5 ∧ 4*n+3 = 3^E*w ∧ 16*z = 27*n+23 ∧
      shortcut^[4] n = z ∧ oddSteps 4 n = 3 := by
  rw [pow_add,show (3:ℕ)^3 = 27 by decide,mul_comm (3^E),mul_assoc] at hw
  have h : 64*z = 27*(3^E*w)+11 := by omega
  obtain ⟨d,hd⟩ : ∃ d : ℕ, z = 20+27*d := ⟨z/27,by omega⟩
  obtain ⟨_,ho,ht⟩ := root_entry d
  exact ⟨11+16*d,by omega,by omega,by omega,ht.trans hd.symm,ho⟩

/-- No clock, root, or word needs to be given. The target and the odd
budget determine the minimum, and the minimizer consumes the full budget. -/
theorem target_root_minimum {z E w : ℕ} (hz : 0 < z) (he : 4 ≤ E)
    (hw : 64*z-11 = 3^(E+3)*w) :
    let v := 2^E*w-1
    0 < v ∧ v+1 = 2^E*w ∧ shortcut^[E+6] v = z ∧ oddSteps (E+6) v = E+3 ∧
    (∀ u s : ℕ, shortcut^[s] u = z → oddSteps s u ≤ E+3 →
      v ≤ u ∧ (v = u → oddSteps s u = E+3)) ∧
    ∃ n : ℕ, 3 ∣ n ∧ v < n ∧ shortcut^[4] n = z ∧
      FreshMeeting n 4 v (E+6) ∧ ∀ a y : ℕ, shortcut^[a] y = n → n ≤ y := by
  obtain ⟨n,hd,hq,_,ht,_⟩ := root_decode hz he hw
  obtain ⟨hn,hv,hl,_,hm,ho,hb⟩ := root_minimum hd he hq
  rw [ht] at hm hb
  rw [add_comm 3] at ho hb
  refine ⟨hv,(root_gain he hq).2.2,hm,ho,hb,n,hn,hl,ht,root_minimum_fresh hd he hq,?_⟩
  intro a y ha
  rw [triple_root hn ha]
  exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos a)

theorem LeastMiss.root_height {x i E : ℕ} (hx : LeastMiss x) (he : 4 ≤ E)
    (hd : 3^(E+3) ∣ 64*shortcut^[i] x-11) :
    3^(E+3)*(x+1) ≤ 2^E*(64*shortcut^[i] x-11) := by
  obtain ⟨w,hw⟩ := hd
  obtain ⟨hv,ha,hm,_⟩ := target_root_minimum (shortcut_pos_iterate hx.pos i) he hw
  have hl := hx.common_floor hv hm
  rw [hw,mul_left_comm (2^E),← ha]
  exact Nat.mul_le_mul_left _ (by omega)

end FormalDerivativeCollatz.Coupling
