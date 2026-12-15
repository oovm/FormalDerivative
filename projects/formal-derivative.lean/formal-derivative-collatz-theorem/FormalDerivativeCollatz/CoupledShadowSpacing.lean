import FormalDerivativeCollatz.CoupledShadowScale

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem ShadowSharp.spacing {n t c v s : ℕ} (hs : ShadowSharp n t c) (hn : 0 < n)
    (he : shortcut^[s] v = shortcut^[t] n) (hr : oddSteps s v = oddSteps t n) :
    ∃ j d : ℕ, s = t+j ∧ 5 ≤ d ∧ shadowNext^[s] d = c ∧
      v+d = 2^j*(n+5) ∧ n*d ≤ 5*v ∧ 2^j*n ≤ v := by
  have hd := hs.2.1
  rw [← hr,← he] at hd
  obtain ⟨d,hp,ht,ha,hw⟩ := shadow_lift_path hs.1 hd
  have hl := hs.scale he hr ha hw
  have hm := (hs.transport hn).1
  have hv := hs.minimum he hr.le
  rw [he,hr] at ha
  have hts : t ≤ s := by
    have hh : 2^t*(shortcut^[t] n+c) ≤ 2^s*(shortcut^[t] n+c) := by
      rw [ha,hm]; exact Nat.mul_le_mul_left _ (by omega)
    have hc := hs.1
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (Nat.le_of_mul_le_mul_right hh (by omega))
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hts
  have hq : v+d = 2^j*(n+5) := by
    rw [pow_add,mul_comm (2^t),mul_assoc,hm,mul_left_comm] at ha
    exact Nat.eq_of_mul_eq_mul_left (by positivity) ha.symm
  refine ⟨j,d,rfl,hp,ht,hq,hl,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < n+5)
  rw [mul_right_comm,← hq]
  nlinarith only [hl]

theorem ShadowSharp.first_gap {n t c v s : ℕ} (hs : ShadowSharp n t c) (hn : 0 < n)
    (he : shortcut^[s] v = shortcut^[t] n) (hr : oddSteps s v = oddSteps t n)
    (hv : v < 2*n) : v = n ∧ s = t := by
  obtain ⟨j,d,hj,hp,_,hq,_,hl⟩ := hs.spacing hn he hr
  have hm := hs.minimum he hr.le
  cases j with
  | zero => simp only [pow_zero,one_mul] at hq; omega
  | succ j =>
    have hu : 2 ≤ 2^(j+1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ j+1)
    have := Nat.mul_le_mul_right n hu
    omega

end FormalDerivativeCollatz.Coupling
