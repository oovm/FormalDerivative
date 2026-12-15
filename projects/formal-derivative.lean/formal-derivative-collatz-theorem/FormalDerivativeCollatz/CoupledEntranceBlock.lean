import FormalDerivativeCollatz.CoupledEntrance

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Group all even inputs before the odd ones to maximize the additive part. -/
theorem offset_scaled_upper (t x : ℕ) :
    fineOffset t x + 2^t ≤ 2^(t-oddSteps t x)*3^oddSteps t x := by
  induction t with
  | zero => simp [fineOffset,oddSteps]
  | succ t ih =>
    have ha (j : ℕ) : oddSteps j x ≤ j := by
      induction j with
      | zero => rfl
      | succ j hh => rw [oddSteps_succ]; omega
    rw [fineOffset,oddSteps_succ]
    rcases Nat.mod_two_eq_zero_or_one (shortcut^[t] x) with h|h
    · rw [h,pow_zero,one_mul,mul_zero,add_zero,add_zero,
        show t+1-oddSteps t x = (t-oddSteps t x)+1 by have := ha t; omega,
        pow_succ' 2 t,pow_succ' 2 (t-oddSteps t x),mul_assoc]
      omega
    · rw [h,pow_one,mul_one,Nat.add_sub_add_right,pow_succ' 2 t,pow_succ 3 (oddSteps t x),
        ← mul_assoc]
      omega

theorem entrance_block_lower {n v r h k c y F : ℕ}
    (he : 2^h*y = 3^r*n+F) (hb : 3^h ≤ F+2^h)
    (hm : shortcut^[h+k] v = y) (hc : 3^r*n = 3^oddSteps (h+k) v*c) :
    2^k*c ≤ v := by
  by_contra! hv
  have hl := Nat.mul_lt_mul_of_pos_left (strict_block_endpoint hv)
    (by positivity : 0 < 3^oddSteps h (shortcut^[k] v))
  rw [add_comm h k,oddSteps_concat,pow_add,mul_comm (3^oddSteps k v),mul_assoc] at hc
  rw [iterate_add_apply] at hm
  rw [← hm,fine_affine] at he
  have := offset_below_odd (shortcut^[k] v) h
  omega

theorem entrance_block_upper {n v r h k c y F : ℕ}
    (he : 2^h*y = 3^r*n+F) (hb : F+2*2^r ≤ 2*3^r)
    (hm : shortcut^[h+k] v = y) (hc : 3^r*n = 3^oddSteps (h+k) v*c)
    (hs : 2^k*3^r < 3^oddSteps (h+k) v) : v ≤ 2^k*c := by
  by_contra! hv
  let q := oddSteps (h+k) v
  have hr : r ≤ q := (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp
    ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos k)).trans hs.le)
  have hratio (j : ℕ) (hj : r ≤ j) : 2^j*3^r ≤ 3^j*2^r := by
    induction j, hj using Nat.le_induction with
    | base => exact le_of_eq (mul_comm _ _)
    | succ j _ ih => rw [pow_succ' 2 j,pow_succ' 3 j,mul_assoc,mul_assoc]; omega
  have hf : 2^k*F < 3^q+fineOffset (h+k) v := by
    have hl := offset_min (h+k) v
    change 3^q ≤ fineOffset (h+k) v+2^q at hl
    have hm' := Nat.mul_le_mul_right (3^r) hl
    have ht := hratio q hr
    have hb' := Nat.mul_le_mul_left (3^q) hb
    have hd : 0 < F ∨ F = 0 := by omega
    rcases hd with hp|hp
    · have hg := Nat.mul_lt_mul_of_pos_right hs hp
      change 2^k*3^r*F < 3^q*F at hg
      apply Nat.lt_of_mul_lt_mul_right (a := 3^r)
      linarith only [hm',ht,hb',hg,show 0 ≤ (3:ℕ)^q * 2^r by positivity]
    · rw [hp,mul_zero]; positivity
  have h₁ := Nat.mul_le_mul_left (3^q) (show 2^k*c+1 ≤ v by omega)
  rw [Nat.mul_succ,mul_left_comm _ (2^k),show 3^q*c = 3^r*n from hc.symm] at h₁
  have h₂ := fine_affine (h+k) v
  rw [hm,pow_add,mul_comm (2^h),mul_assoc,he,mul_add] at h₂
  change _ = 3^q*v+_ at h₂
  omega

end FormalDerivativeCollatz.Coupling
