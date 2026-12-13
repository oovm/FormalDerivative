module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

public section

/-! A monotone cumulative mass assigns at most one unit to any finite collection of distinct translates by the interval length. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped Classical

theorem interval_increment_sum (F : ℝ → ℝ) (hF : Monotone F)
    (hlo : ∀ x, 0 ≤ F x) (hhi : ∀ x, F x ≤ 1)
    {b : ℝ} (hb : 0 ≤ b) (x : ℝ) (s : Finset ℤ) :
    ∑ k ∈ s, (F (x + k*b + b) - F (x + k*b)) ≤ 1 := by
  have aux (u : Finset ℤ) (a : ℝ) (ha : ∀ k ∈ u, a ≤ x + k*b) :
      ∑ k ∈ u, (F (x + k*b + b) - F (x + k*b)) ≤ 1 - F a := by
    induction u using Finset.strongInductionOn generalizing a with
    | _ u ih =>
      by_cases hu : u.Nonempty
      · let i := u.min' hu
        have hi : i ∈ u := u.min'_mem hu
        have he : ∀ k ∈ u.erase i, x + i*b + b ≤ x + k*b := by
          intro k hk
          obtain ⟨hne,hku⟩ := mem_erase.mp hk
          have hlt : i < k := lt_of_le_of_ne (u.min'_le _ hku) (Ne.symm hne)
          have hle : (i:ℝ) + 1 ≤ k := by exact_mod_cast (show i + 1 ≤ k by omega)
          linarith only [mul_le_mul_of_nonneg_right hle hb]
        have hr := ih (u.erase i) (erase_ssubset hi) _ he
        rw [← add_sum_erase _ _ hi]
        linarith only [hr,hF (ha i hi)]
      · rw [not_nonempty_iff_eq_empty.mp hu,sum_empty]
        exact sub_nonneg.mpr (hhi a)
  by_cases hs : s.Nonempty
  · let a := x + (s.min' hs : ℝ)*b
    have he : ∀ k ∈ s, a ≤ x + k*b := fun k hk =>
      add_le_add_right (mul_le_mul_of_nonneg_right (Int.cast_le.mpr (s.min'_le k hk)) hb) _
    exact (aux s a he).trans (sub_le_self _ (hlo a))
  · simp [not_nonempty_iff_eq_empty.mp hs]

end FormalDerivativeElementary
