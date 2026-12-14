import FormalDerivativeCollatz.TriadicReturn
import Mathlib.Data.Nat.Dist

/-! A discrepancy between an integer orbit and its pure input term is
integral after clearing the denominator. Each odd step cancels a factor
of three from that denominator until none of the prescribed factors remain. -/

namespace FormalDerivativeCollatz

open Function
set_option autoImplicit false
set_option maxHeartbeats 800000

def clearingCost (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | r+1 => (3^(r+1)*q+3)*clearingCost q r

private theorem odd_dist_step {d n : ℕ} (hd : Odd d) (hn : n%2 = 1) (z : ℕ) :
    2 * Nat.dist (d*shortcut n) (3*z) ≤
      (d+3) * Nat.dist (d*n) (2*z) := by
  have hp : 0 < Nat.dist (d*n) (2*z) := Nat.dist_pos_of_ne (by
    have := Nat.odd_iff.mp (hd.mul (Nat.odd_iff.mpr hn))
    omega)
  have hc := Nat.le_mul_of_pos_right d hp
  have ht : 2*(d*shortcut n) = 3*(d*n)+d := by
    rw [mul_left_comm,twice_shortcut,hn]
    ring
  rw [← Nat.dist_mul_left,ht,add_mul]
  unfold Nat.dist at *
  omega

private theorem even_dist_step {n : ℕ} (hn : n%2 = 0) (d z : ℕ) :
    2 * Nat.dist (d*shortcut n) z = Nat.dist (d*n) (2*z) := by
  rw [← Nat.dist_mul_left,mul_left_comm,twice_shortcut,hn]
  simp

theorem rational_discrepancy_bound {q : ℕ} (hq : Odd q) (r j n y : ℕ)
    (hne : 3^oddSteps j n*y ≠ 3^r*q*shortcut^[j] n) :
    2^j ≤ clearingCost q r * (q+3)^oddSteps j n *
      Nat.dist (3^r*q*n) (2^j*y) := by
  induction j generalizing r n y with
  | zero =>
    simp only [oddSteps, pow_zero, one_mul, iterate_zero_apply, mul_one] at hne ⊢
    have hc : 0 < clearingCost q r := by
      clear hne
      induction r with
      | zero => exact Nat.zero_lt_one
      | succ r ih => rw [clearingCost]; positivity
    exact Nat.one_le_of_lt (Nat.mul_pos hc (Nat.dist_pos_of_ne (Ne.symm hne)))
  | succ j ih =>
    rw [oddSteps_head,iterate_succ_apply,pow_add] at hne
    rw [oddSteps_head,pow_add (q+3),pow_succ' 2 j,mul_assoc 2 (2^j)]
    rcases Nat.mod_two_eq_zero_or_one n with hn|hn <;> rw [hn] at hne ⊢
    · simp only [pow_zero,one_mul] at hne ⊢
      rw [← even_dist_step hn,mul_left_comm _ 2]
      exact Nat.mul_le_mul_left 2 (ih r _ y hne)
    · have hd : Odd (3^r*q) := ((by decide : Odd 3).pow).mul hq
      have hs := odd_dist_step hd hn (2^j*y)
      cases r with
      | zero =>
        simp only [pow_zero,one_mul,pow_one] at hne hs ⊢
        have hi := ih 0 (shortcut n) (3*y) (by
          simp only [pow_zero,one_mul]
          rw [mul_left_comm _ 3, ← mul_assoc]
          exact hne)
        rw [pow_zero,one_mul,mul_left_comm (2^j) 3] at hi
        calc
          _ ≤ 2 * (clearingCost q 0 * (q+3)^oddSteps j (shortcut n) *
                Nat.dist (q*shortcut n) (3*(2^j*y))) := Nat.mul_le_mul_left 2 hi
          _ = clearingCost q 0 * (q+3)^oddSteps j (shortcut n) *
              (2*Nat.dist (q*shortcut n) (3*(2^j*y))) := mul_left_comm _ _ _
          _ ≤ _ := (Nat.mul_le_mul_left _ hs).trans_eq (by ring)
      | succ r =>
        have he : 3^oddSteps j (shortcut n)*y ≠ 3^r*q*shortcut^[j] (shortcut n) := by
          intro h
          apply hne
          rw [pow_one,pow_succ' 3 r,mul_assoc 3,h]
          ring
        have hi := ih r (shortcut n) y he
        have hl : 2*Nat.dist (3^r*q*shortcut n) (2^j*y) ≤
            (3^(r+1)*q+3) * Nat.dist (3^(r+1)*q*n) (2*(2^j*y)) := by
          refine le_trans ?_ hs
          rw [pow_succ' 3 r,mul_assoc 3,mul_assoc 3, Nat.dist_mul_left]
          exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by decide))
        rw [clearingCost,pow_one]
        calc
          _ ≤ 2 * (clearingCost q r * (q+3)^oddSteps j (shortcut n) *
                Nat.dist (3^r*q*shortcut n) (2^j*y)) := Nat.mul_le_mul_left 2 hi
          _ = clearingCost q r * (q+3)^oddSteps j (shortcut n) *
              (2*Nat.dist (3^r*q*shortcut n) (2^j*y)) := mul_left_comm _ _ _
          _ ≤ _ := (Nat.mul_le_mul_left _ hl).trans (by
            apply le_trans (Nat.le_mul_of_pos_left _ (show 0 < q+3 by omega))
            exact le_of_eq (by ring))

theorem rational_prefix_scale {d y j : ℕ} (hd : 0 < d) (hs : d ≤ 2^j*y) :
    let n := dyadicPrefix ((y:ℝ)/d) j
    3^oddSteps j n ≤ 2*d*shortcut^[j] n ∧ Nat.dist (d*n) (2^j*y) < d := by
  dsimp only
  rw [prefix_nat_fraction]
  let n := 2^j*y/d
  have hq : d*n ≤ 2^j*y := Nat.mul_div_le _ _
  have hr : 2^j*y < d*n+d := by
    have ht := Nat.mod_lt (2^j*y) hd
    have he := Nat.mod_add_div (2^j*y) d
    unfold n
    omega
  refine ⟨?_,by change Nat.dist (d*n) _ < d; unfold Nat.dist; omega⟩
  have hn : 0 < n := Nat.div_pos hs hd
  have hle : 2^j ≤ 2*d*n := by
    have := Nat.le_mul_of_pos_right (2^j) (show 0 < y by
      by_contra! hz
      simp [Nat.eq_zero_of_le_zero hz] at hs
      omega)
    rw [mul_assoc]
    have := Nat.le_mul_of_pos_right d hn
    omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos j)
  calc
    _ ≤ 2*d*n*3^oddSteps j n := Nat.mul_le_mul_right _ hle
    _ = 2*d*(3^oddSteps j n*n) := by ring
    _ ≤ 2*d*(2^j*shortcut^[j] n) := Nat.mul_le_mul_left _ (by rw [fine_affine]; omega)
    _ = _ := by ring

theorem rational_endpoint_growth {q r j y e : ℕ} (hq : Odd q)
    (hs : 3^r*q ≤ 2^j*y) (he : q+3 ≤ 3^e) :
    let d := 3^r*q
    let n := dyadicPrefix ((y:ℝ)/d) j
    3^oddSteps j n*y = d*shortcut^[j] n ∨
      2^j ≤ clearingCost q r * (2*d*shortcut^[j] n)^e * d := by
  dsimp only
  let d := 3^r*q
  let n := dyadicPrefix ((y:ℝ)/d) j
  have hq' := Nat.odd_iff.mp hq
  have hd : 0 < d := Nat.mul_pos (by positivity) (by omega)
  obtain ⟨h₁,h₂⟩ := rational_prefix_scale hd hs
  by_cases hx : 3^oddSteps j n*y = d*shortcut^[j] n
  · exact Or.inl hx
  right
  refine (rational_discrepancy_bound hq r j n y hx).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ ?_) h₂.le)
  calc
    _ ≤ (3^e)^oddSteps j n := Nat.pow_le_pow_left he _
    _ = (3^oddSteps j n)^e := by rw [← pow_mul, mul_comm e, pow_mul]
    _ ≤ _ := Nat.pow_le_pow_left h₁ e

end FormalDerivativeCollatz
