import FormalDerivativeCollatz.RationalDiscrepancy
import FormalDerivativeCollatz.TernaryTarget

/-! A single congruence gives two consecutive exact returns, repeated
along an arithmetic progression of levels. -/

namespace FormalDerivativeCollatz

open Function
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem ternary_return_progression {y : ℕ} (hy : y%3 ≠ 0) (r : ℕ) :
    ∃ H ≥ 2, ∀ l : ℕ, 3^(r+1) ∣ 2^(H+2*3^r*l)*y+1 := by
  have hu : (4*y)%3 ≠ 0 := by omega
  have ht : 0 < 3^r := by positivity
  have hc : (3^(r+1)-1)%3 ≠ 0 := by rw [pow_succ']; omega
  obtain ⟨h,t,_,he⟩ := hit_ternary_target hu hc (r+1) 0
  obtain ⟨u,_,hp⟩ := ternary_turn r
  refine ⟨h+2,by omega,fun l => ?_⟩
  induction l with
  | zero =>
    refine ⟨t+1,?_⟩
    rw [mul_zero,add_zero,pow_add,mul_assoc,show 2^2 = 4 by decide,he,mul_add,mul_one]
    have : 0 < 3^(r+1) := by positivity
    omega
  | succ l ih =>
    rw [Nat.mul_succ,← add_assoc,pow_add 2 _ (2*3^r),mul_right_comm _ _ y,hp]
    obtain ⟨v,hv⟩ := ih
    refine ⟨v + 2^(h+2+2*3^r*l)*y*u,?_⟩
    rw [mul_add (3^(r+1)) v, ← hv]
    ring

private theorem complement_of_dvd {a b d : ℕ} (hb : 0 < b) (hbd : b ≤ d)
    (hd : d ∣ a+b) : a%d+b = d := by
  have hm := Nat.mod_lt a (by omega : 0 < d)
  have he : (a%d+b)%d = 0 := by
    rw [Nat.mod_add_mod, Nat.mod_eq_zero_of_dvd hd]
  obtain ⟨t,ht⟩ := Nat.dvd_of_mod_eq_zero he
  rcases (show t = 0 ∨ t = 1 ∨ 2 ≤ t by omega) with h|h|h
  · simp [h] at ht
    omega
  · simpa [h] using ht
  · have := Nat.mul_le_mul_left d h
    omega

theorem triadic_consecutive_returns {y : ℕ} (hy : y%3 ≠ 0) (r : ℕ) :
    ∃ H ≥ 2, ∀ l : ℕ, ∀ i ≤ 1,
      let j := H+2*3^r*l+r+i
      let n := dyadicPrefix ((y:ℝ)/↑(3^(r+1):ℕ)) j
      shortcut^[j] n = y ∧ oddSteps j n = r+1 := by
  obtain ⟨H,hH,h⟩ := ternary_return_progression hy r
  refine ⟨H,hH,fun l i hi => ?_⟩
  dsimp only
  apply (triadic_return_iff (by omega : r+2 ≤ H+2*3^r*l+r+i)).mpr
  have hm : 2^(r+i) ≤ 3^(r+1) :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : r+i ≤ r+1)).trans
      (Nat.pow_le_pow_left (by decide) _)
  have hv : 3^(r+1) ∣ 2^(H+2*3^r*l+r+i)*y+2^(r+i) := by
    rw [add_assoc _ r i,pow_add _ _ (r+i),mul_right_comm,← Nat.succ_mul]
    exact dvd_mul_of_dvd_left (h l) _
  have he := complement_of_dvd (by positivity) hm hv
  unfold ReturnRemainder
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · exact Or.inr he
  · exact Or.inl he

end FormalDerivativeCollatz
