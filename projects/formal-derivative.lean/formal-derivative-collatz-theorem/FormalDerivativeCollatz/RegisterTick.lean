import FormalDerivativeCollatz.FirstHitResidue
import FormalDerivativeCollatz.OrdinaryOrbit

/-! Store (n,Q), so R = n - 2Q. In the shortcut clock each tick ends
with a division. A skipped odd operation cannot cause the first crossing. -/

namespace FormalDerivativeCollatz

open Function Finset
set_option autoImplicit false
set_option maxHeartbeats 800000

abbrev Register := ℕ × ℕ

def frStart (n : ℕ) : Register := (n,n/2)

def frStep (s : Register) : Register :=
  (ordinary s.1, if s.1%2 = 0 then s.2/2 else 3*s.2)

def frTick (s : Register) : Register :=
  (shortcut s.1, 3^(s.1%2)*s.2/2)

def Crossed (s : Register) : Prop := 3*s.2 ≤ s.1

theorem frTick_project (s : Register) (k : ℕ) :
    (frTick^[k] s).1 = shortcut^[k] s.1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply',iterate_succ_apply']; exact congrArg shortcut ih

theorem frTick_valid {s : Register} (hs : 2*s.2 < s.1) :
    2*(frTick s).2 < (frTick s).1 := by
  rcases Nat.mod_two_eq_zero_or_one s.1 with he|he <;>
    simp [frTick,shortcut,he] <;> omega

theorem frTick_ordinary (s : Register) :
    frStep^[1+s.1%2] s = frTick s := by
  rcases Nat.mod_two_eq_zero_or_one s.1 with he|he
  · simp [frStep,frTick,shortcut,ordinary,he]
  · have hm : (3*s.1+1)%2 = 0 := by omega
    rw [he,iterate_succ_apply,iterate_one]
    simp [frStep,frTick,shortcut,ordinary,he,hm]

theorem frTick_clock (s : Register) (k : ℕ) :
    frStep^[k+oddSteps k s.1] s = frTick^[k] s := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [oddSteps_succ,← frTick_project s,
      show k+1+(oddSteps k s.1+(frTick^[k] s).1%2) =
        (1+(frTick^[k] s).1%2)+(k+oddSteps k s.1) by omega,
      iterate_add_apply,ih,frTick_ordinary,iterate_succ_apply']

theorem frStep_crossing_tick {s : Register} (d : ℕ)
    (h : Crossed (frStep^[d] s)) (hf : ∀ j < d, ¬ Crossed (frStep^[j] s)) :
    ∃ k : ℕ, d = k+oddSteps k s.1 := by
  have aux (b : ℕ) (hb : d ≤ b+oddSteps b s.1) : ∃ k : ℕ, d = k+oddSteps k s.1 := by
    induction b with
    | zero => exact ⟨0,by simp [oddSteps] at hb ⊢; omega⟩
    | succ b ih =>
      by_cases hl : d ≤ b+oddSteps b s.1
      · exact ih hl
      by_cases he : d = b+1+oddSteps (b+1) s.1
      · exact ⟨b+1,he⟩
      rw [oddSteps_succ] at hb he
      have ho : (shortcut^[b] s.1)%2 = 1 := by omega
      have hd : d = b+oddSteps b s.1+1 := by omega
      have hn := hf (b+oddSteps b s.1) (by omega)
      rw [hd,iterate_succ_apply',frTick_clock] at h
      rw [frTick_clock] at hn
      rw [← frTick_project s] at ho
      simp [Crossed,frStep,ordinary,ho] at h hn
      omega
  exact aux d (by omega)

noncomputable def frRatio (s : Register) : ℝ := (s.2 : ℝ) / s.1

theorem frRatio_tick {s : Register} (hs : 2*s.2 < s.1) :
    frRatio (frTick s) ≤ frRatio s ∧ frRatio s ≤ frRatio (frTick s) + (s.1 : ℝ)⁻¹ ∧
      (Odd s.1 → 0 < s.2 → frRatio (frTick s) < frRatio s) := by
  have hp : 0 < (s.1 : ℝ) := by exact_mod_cast (show 0 < s.1 by omega)
  have ht := frTick_valid hs
  have hp' : 0 < ((frTick s).1 : ℝ) := by exact_mod_cast (show 0 < (frTick s).1 by omega)
  unfold frRatio
  rw [div_le_div_iff₀ hp' hp,← sub_le_iff_le_add',div_sub_div _ _ hp.ne' hp'.ne',div_le_iff₀
    (mul_pos hp hp'),inv_mul_cancel_left₀ hp.ne',sub_le_iff_le_add,div_lt_div_iff₀ hp' hp]
  have ha : (frTick s).2 * s.1 ≤ s.2 * (frTick s).1 ∧
      s.2 * (frTick s).1 ≤ (frTick s).1 + (frTick s).2 * s.1 ∧
      (Odd s.1 → 0 < s.2 → (frTick s).2 * s.1 < s.2 * (frTick s).1) := by
    have he := twice_shortcut s.1
    have hl : 2*(frTick s).2 ≤ 3^(s.1%2)*s.2 := Nat.mul_div_le _ _
    have hu : 3^(s.1%2)*s.2 ≤ 2*(frTick s).2+1 := by simp only [frTick]; omega
    change 2*(frTick s).1 = _ at he
    rcases Nat.mod_two_eq_zero_or_one s.1 with h|h <;>
      rw [h] at he hl hu <;> simp only [pow_zero,pow_one,one_mul] at he hl hu
    · exact ⟨by nlinarith,by nlinarith,fun ho => by have := Nat.odd_iff.mp ho; omega⟩
    · exact ⟨by nlinarith,by nlinarith,fun _ hq => by nlinarith⟩
  rw [mul_comm (s.1 : ℝ) ((frTick s).2 : ℝ)]
  exact_mod_cast ha

end FormalDerivativeCollatz
