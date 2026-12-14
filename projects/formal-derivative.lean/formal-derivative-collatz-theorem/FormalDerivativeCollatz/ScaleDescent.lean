import FormalDerivativeCollatz.ScaleFrequency
import FormalDerivativeCollatz.FloorDescent
import FormalDerivativeCollatz.SubunitOffset

/-! Uniform descent on translated blocks of positive scale parameters.
The count is over parameters, not over times on one orbit. -/

namespace FormalDerivativeCollatz

open Finset
set_option autoImplicit false
set_option maxHeartbeats 800000

def ScaleDrop (i r : ℕ) : Prop :=
  ∃ d ≤ 8*r+1, ordinary^[d] (scalePeak i) < scalePeak i ∧
    (ordinary^[d] (scalePeak i) < 32 ∨ 2*32^r*ordinary^[d] (scalePeak i) ≤ 28^r*scalePeak i)

theorem scale_drop_of_few_odd {i r : ℕ} (hi : 0 < i)
    (ho : oddSteps (5*r) (scaleNext i) < 3*r) : ScaleDrop i r := by
  have hl : 32 ≤ scalePeak i := by
    have h := (scale_peak_spec i).1
    have hp : 3^3 ≤ (3:ℕ)^(20*i) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have ht : oddSteps (5*r+1) (scalePeak i) ≤ 3*r := by
    rw [oddSteps_head,Nat.odd_iff.mp (scale_peak_spec i).2]
    unfold scaleNext at ho
    omega
  obtain ⟨d,hd,hn⟩ := ordinary_floor_or_decay ht
  refine ⟨d,hd,?_,hn⟩
  rcases hn with h|h
  · exact h.trans_le hl
  · apply Nat.lt_of_mul_lt_mul_left
    exact lt_of_le_of_lt h (Nat.mul_lt_mul_of_pos_right
      (show 28^r < 2*32^r from (Nat.pow_le_pow_left (by decide : 28 ≤ 32) r).trans_lt
        (by have : 0 < (32:ℕ)^r := by positivity
            omega)) (by omega))

theorem scale_miss_card (s : Finset ℕ) {b r : ℕ} (hb : 0 < b)
    (hs : s ⊆ Ico b (b+32^r)) (hf : ∀ i ∈ s, ¬ ScaleDrop i r) : s.card ≤ 31^r := by
  apply scale_many_odd s b r hs
  intro i hi
  exact le_of_not_gt (fun ho => hf i hi (scale_drop_of_few_odd
    (hb.trans_le (mem_Ico.mp (hs hi)).1) ho))

theorem scale_no_descent_card (s : Finset ℕ) {b r : ℕ} (hb : 0 < b)
    (hs : s ⊆ Ico b (b+32^r))
    (hf : ∀ i ∈ s, ∀ d ≤ 8*r+1, scalePeak i ≤ ordinary^[d] (scalePeak i)) :
    s.card ≤ 31^r := by
  apply scale_miss_card s hb hs
  rintro i hi ⟨d,hd,hlt,_⟩
  exact hlt.not_ge (hf i hi d hd)

end FormalDerivativeCollatz
