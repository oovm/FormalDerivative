import FormalDerivativeCollatz.OutsideJump

/-! The even predecessor costs twice the current minimum. Only a
surviving target congruent to two modulo three can beat that price. -/

namespace FormalDerivativeCollatz

open Function
set_option autoImplicit false
set_option maxHeartbeats 750000

theorem outside_odd_preimage {z k : ℕ} (hz : z%3 = 2) (ht : 2 < shortcut^[k] z) :
    firstOutside (k+1) ≤ (2*z-1)/3 := by
  have he : shortcut ((2*z-1)/3) = z := by
    unfold shortcut
    split <;> omega
  exact firstOutside_le (by omega) (by rw [iterate_succ_apply,he]; exact ht)

theorem firstOutside_not_two_mod_three (k : ℕ) : firstOutside k % 3 ≠ 2 := by
  intro hz
  have ht := outside_odd_preimage hz (firstOutside_spec k).2
  have hh : firstOutside k ≤ firstOutside (k+1) := firstOutside_mono (Nat.le_succ k)
  have := firstOutside_gt_two k
  omega

theorem firstOutside_below_double_iff (k : ℕ) :
    firstOutside (k+1) < 2*firstOutside k ↔
      ∃ z, firstOutside k ≤ z ∧ z < 3*firstOutside k ∧ z%3 = 2 ∧ 2 < shortcut^[k] z := by
  constructor
  · intro hl
    obtain ⟨hp,ht⟩ := firstOutside_spec (k+1)
    rw [iterate_succ_apply] at ht
    have hb := firstOutside_le (shortcut_pos hp) ht
    refine ⟨_,hb,?_,?_,ht⟩ <;> unfold shortcut at hb ⊢ <;> split at hb <;> split <;> omega
  · rintro ⟨z,_,hu,hz,ht⟩
    have := outside_odd_preimage hz ht
    omega

theorem firstOutside_one_mod_three {k : ℕ} (hm : firstOutside k % 3 = 1) :
    3*firstOutside (k+1) ≤ 4*firstOutside k-1 := by
  have hh : 2 < shortcut^[k] (2*firstOutside k) := by
    have ht := (firstOutside_spec k).2
    cases k with
    | zero => simp only [iterate_zero_apply] at *; omega
    | succ k =>
      rw [iterate_succ_apply,show shortcut (2*firstOutside (k+1)) = firstOutside (k+1)
        by simp [shortcut]]
      rw [iterate_succ_apply'] at ht
      have hs (v : ℕ) (h : 2 < shortcut v) : 2 < v := by
        unfold shortcut at h
        split at h <;> omega
      exact hs _ ht
  have := outside_odd_preimage (show (2*firstOutside k)%3 = 2 by omega) hh
  omega

end FormalDerivativeCollatz
