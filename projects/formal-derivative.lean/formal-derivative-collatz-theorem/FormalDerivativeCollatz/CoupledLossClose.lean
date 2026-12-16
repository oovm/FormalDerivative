import FormalDerivativeCollatz.CoupledLossCut

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

variable {x a : ℕ → ℕ} {i j u v H : ℕ}

/-- Only the endpoint must be high. The odd growth bound propagates
    that lower bound backwards to every input of this short interval. -/
theorem loss_tail_close (h : ∀ t, 2^a t*x (t+1) = 3*x t+1)
    (ho : ∀ t, Odd (x t)) (hd : j ≤ i+H) (hh : 2^(13*H) ≤ x j) :
    lagTail x i - lagTail x (j+1) ≤ ((H:ℝ)+1)/2^(12*H) := by
  have hp (t : ℕ) : 0 < x t := by have := Nat.odd_iff.mp (ho t); omega
  by_cases hij : i ≤ j
  · let d := j+1-i
    have he : i+d = j+1 := by unfold d; omega
    have hs := lag_tail_level x i d
    unfold lagLevel at hs
    rw [he] at hs
    have hb : (∑ t ∈ range d, lagError (x (i+t))) ≤
        ∑ _t ∈ range d, 1/(2:ℝ)^(12*H) := by
      apply sum_le_sum
      intro t ht
      have ht' := mem_range.mp ht
      have hil : i+t ≤ j := by unfold d at ht'; omega
      have hc := prefix_shift_height h ho hil
      have hm : (2:ℕ)^(j-(i+t))*2^(12*H) ≤ 2^(j-(i+t))*x (i+t) := by
        rw [← pow_add]
        exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : j-(i+t)+12*H ≤ 13*H)).trans
          (hh.trans hc)
      have hw := (mul_le_mul_iff_right₀ (by positivity : 0 < (2:ℕ)^(j-(i+t)))).mp hm
      rw [lag_error_step (hp _) (h (i+t))]
      exact (odd_phase_step (hp _) (hp _) (h (i+t))).2.trans
        (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hw))
    rw [sum_const,card_range,nsmul_eq_mul,← mul_div_assoc,mul_one] at hb
    have hw : (d:ℝ) ≤ H+1 := by exact_mod_cast (show d ≤ H+1 by unfold d; omega)
    linarith only [hs,hb.trans (div_le_div_of_nonneg_right hw (by positivity : 0 ≤ (2:ℝ)^(12*H)))]
  exact (sub_nonpos.mpr ((lag_tail_decreases hp).antitone (show j+1 ≤ i by omega))).trans
    (by positivity)

/-- Two close pairs with high endpoints see almost the same cut. -/
theorem loss_cut_close (h : ∀ t, 2^a t*x (t+1) = 3*x t+1)
    (ho : ∀ t, Odd (x t)) (hH : 0 < H) (hu : u ≤ i+H) (hj : j ≤ v+H)
    (hh : 2^(13*H) ≤ x u) (hk : 2^(13*H) ≤ x j)
    {c d : ℝ} (hc : c ≤ lagTail x (i+1) - lagTail x (j+1))
    (hd : lagTail x u - lagTail x v < d) :
    c-d < 1 / ((3:ℝ)^(2*H)+1) := by
  have hp (t : ℕ) : 0 < x t := by have := Nat.odd_iff.mp (ho t); omega
  have hm := (lag_tail_decreases hp).antitone
  have ha := loss_tail_close h ho hu hh
  have hb := loss_tail_close h ho hj hk
  have hw : 2*(((H:ℝ)+1)/2^(12*H)) ≤ 1/((3:ℝ)^(2*H)+1) := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    have hs := prefix_valley_scale (2*H) (by omega)
    rw [show 6*(2*H) = 12*H by omega] at hs
    exact (mul_le_mul_of_nonneg_right (by push_cast; linarith : 2*((H:ℝ)+1) ≤ ↑(2*H : ℕ)+4)
      (by positivity : 0 ≤ (3:ℝ)^(2*H)+1)).trans (by exact_mod_cast hs)
  linarith only [hc,hd,ha,hb,hw,hm (Nat.le_succ i),hm (Nat.le_succ u)]

end FormalDerivativeCollatz.Coupling
