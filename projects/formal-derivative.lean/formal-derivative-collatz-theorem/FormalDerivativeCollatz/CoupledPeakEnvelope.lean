import FormalDerivativeCollatz.CoupledPeakBridge

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

def wordExtra (m : ℕ) := 2*m+2*3^(m+1)

def bridgeLength (m : ℕ) := 2*3^(m+1)+7*(m+1)

theorem bridge_room (m : ℕ) :
    2^(2*3^(m+1))+4*3^(m+1) ≤ 2^(bridgeLength m) := by
  have h : 2*3^(m+1) < (2:ℕ)^(2*3^(m+1)) := Nat.lt_pow_self (by decide)
  have ht := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 2*3^(m+1)+2 ≤ bridgeLength m by unfold bridgeLength; omega)
  rw [pow_add _ _ 2] at ht
  omega

theorem bridge_input_bound {m x : ℕ} (hx : x ≤ 3*2^(2*m)) (ho : oddSteps (2*m) x = m) :
    2^(2*3^(m+1))+3*shortcut^[2*m] x ≤ 2^(bridgeLength m) := by
  have h := shortcut_affine_upper (2*m) x
  rw [ho] at h
  have hh : shortcut^[2*m] x < 4*3^m := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2^(2*m))
    exact h.trans_le ((Nat.mul_le_mul_left _ (show x+2^(2*m) ≤ 4*2^(2*m) by omega)).trans_eq
      (by ring))
  have ht := bridge_room m
  rw [pow_succ 3 m] at ht ⊢
  omega

theorem bridge_envelope {m w y j : ℕ} (hp : 0 < w) (ho : oddSteps (2*m) w = m)
    (hj : j < 2*3^(m+1))
    (he : 2^(bridgeLength m)*y = 2^j+3*shortcut^[2*m] w) :
    2^(2*m+bridgeLength m)*(y-1) ≤ 3^(m+1)*(w-1) ∧
      3^(m+1)*w ≤ 2^(2*m+bridgeLength m)*y := by
  have hl := shortcut_affine_upper (2*m) w
  have hr := side_envelope w (2*m)
  rw [ho] at hl hr
  have ht := Nat.pow_le_pow_right (by decide : 0 < 2) hj.le
  have hb := bridge_room m
  have hs : 2^j+2*3^(m+1) ≤ 2^(bridgeLength m) := by omega
  have hu := Nat.mul_le_mul_left (2^(2*m)) hs
  have hd := Nat.le_mul_of_pos_right (3^(m+1)) (Nat.two_pow_pos (2*m))
  rw [pow_add, mul_assoc _ _ y,he]
  constructor
  · rw [Nat.mul_sub,Nat.mul_one,Nat.mul_sub,Nat.mul_one,mul_assoc _ _ y,he]
    apply Nat.sub_le_iff_le_add.mpr
    have hn := Nat.sub_add_cancel (Nat.le_mul_of_pos_right (3^(m+1)) hp)
    rw [pow_succ 3 m] at hn hu hd ⊢
    linarith only [hl,hu,hd,hn]
  · rw [pow_succ 3 m]
    linarith only [hr,Nat.zero_le (2^(2*m)*2^j)]

end FormalDerivativeCollatz.Coupling
