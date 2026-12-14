import FormalDerivativeCollatz.GapInduction
import FormalDerivativeCollatz.OrdinaryResidue

/-! Retain the common input parameter while adjoining a new row.
Comparing its two first values also identifies the odd step counts. -/

namespace FormalDerivativeCollatz

open Function
set_option autoImplicit false
set_option maxHeartbeats 900000

theorem consecutive_meeting (m : ℕ) :
    ∃ k b : ℕ, 0 < b ∧ ∀ i ≤ m, ∀ t : ℕ,
      shortcut^[k] (b+i+2^k*t) = shortcut^[k] (b+2^k*t) := by
  induction m with
  | zero => exact ⟨0,1,by decide,fun i hi t => by rw [show i = 0 by omega,add_zero]⟩
  | succ m ih =>
    obtain ⟨k,b,hb,h⟩ := ih
    obtain ⟨l,c,hc⟩ := affine_meeting_powers (shortcut^[k] (b+(m+1))) (shortcut^[k] b)
      (oddSteps k (b+(m+1))) (oddSteps k b)
    refine ⟨l+k,b+2^k*c,by omega,?_⟩
    intro i hi t
    rw [show b+2^k*c+i+2^(l+k)*t = b+i+2^k*(c+2^l*t) by ring,
      show b+2^k*c+2^(l+k)*t = b+2^k*(c+2^l*t) by ring,iterate_add_apply,iterate_add_apply]
    rcases Nat.eq_or_lt_of_le hi with he|hlt
    · rw [he,(shortcut_lift k (b+(m+1)) _).2,(shortcut_lift k b _).2]
      exact hc t
    · rw [h i (by omega)]

theorem meeting_equal_counts {k u v : ℕ}
    (h : ∀ t : ℕ, shortcut^[k] (u+2^k*t) = shortcut^[k] (v+2^k*t)) :
    oddSteps k u = oddSteps k v := by
  have h0 := h 0
  have h1 := h 1
  simp only [mul_zero,add_zero] at h0
  rw [(shortcut_lift k u _).2,(shortcut_lift k v _).2,h0,mul_one,mul_one] at h1
  exact Nat.pow_right_injective (by decide : 1 < 3) (Nat.add_left_cancel h1)

theorem consecutive_unit_meeting (m : ℕ) :
    ∃ k b r c : ℕ, 0 < b ∧ c%3 ≠ 0 ∧ ∀ i ≤ m, ∀ t : ℕ,
      shortcut^[k] (b+i+2^k*t) = c+3^r*t ∧ oddSteps k (b+i+2^k*t) = r ∧
      ordinary^[k+r] (b+i+2^k*t) = c+3^r*t := by
  obtain ⟨k,b,hb,h⟩ := consecutive_meeting m
  obtain ⟨d,hd⟩ := choose_row_bit (shortcut^[k] b) (3^oddSteps k b) ((by decide : Odd 3).pow)
    1 (by decide)
  let w := b+2^k*d
  have hw : shortcut^[k] w % 2 = 1 := by unfold w; rw [(shortcut_lift _ _ _).2]; exact hd
  have he : ∀ i ≤ m, ∀ t : ℕ,
      shortcut^[k+1] (w+i+2^(k+1)*t) = shortcut^[k+1] (w+2^(k+1)*t) := by
    intro i hi t
    unfold w
    rw [show b+2^k*d+i+2^(k+1)*t = b+i+2^k*(d+2*t) by ring,
        show b+2^k*d+2^(k+1)*t = b+2^k*(d+2*t) by ring,
        iterate_succ_apply',iterate_succ_apply',h i hi]
  have hu : shortcut^[k+1] w % 3 ≠ 0 := by
    rw [iterate_succ_apply']
    have ht := twice_shortcut (shortcut^[k] w)
    rw [hw,pow_one] at ht
    omega
  refine ⟨k+1,w,oddSteps (k+1) w,shortcut^[k+1] w,by unfold w; omega,hu,?_⟩
  intro i hi t
  have hq := (he i hi t).trans (shortcut_lift (k+1) w t).2
  have hr := (shortcut_lift (k+1) (w+i) t).1.trans (meeting_equal_counts (he i hi))
  refine ⟨hq,hr,?_⟩
  have hx := (shortcut_ordinary_counts (w+i+2^(k+1)*t) (k+1)).1
  rw [hr] at hx
  exact hx.trans hq

end FormalDerivativeCollatz
