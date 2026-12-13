module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range
import Mathlib.Tactic

public section

/-! Deterministic avoidance of finitely many closed strips in a prescribed interval. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped Classical

/-- One forbidden centre removes at most one of the equally spaced candidates.
The strict clearance also excludes both endpoints of a closed strip. -/
theorem avoid_finite_strips (E : Finset ℝ) {a w ε : ℝ} (hε : 0 < ε)
    (hw : (E.card:ℝ) * (3*ε) ≤ w) :
    ∃ x ∈ Set.Icc a (a+w), ∀ e ∈ E, ε < |x-e| := by
  let S := range (E.card+1)
  let x := fun i : ℕ => a + i * (3*ε)
  have hx (i : ℕ) (hi : i ∈ S) : x i ∈ Set.Icc a (a+w) := by
    have h : (i:ℝ) ≤ E.card := Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hi))
    exact ⟨le_add_of_nonneg_right (by positivity),add_le_add_right
      ((mul_le_mul_of_nonneg_right h (by positivity)).trans hw) _⟩
  by_contra! h
  have hbad : ∀ i ∈ S, ∃ e ∈ E, |x i-e| ≤ ε := fun i hi => h (x i) (hx i hi)
  choose! f hf hclose using hbad
  have sep (i j : ℕ) (hij : i < j) : x i + 2*ε < x j := by
    have hs : (i:ℝ) + 1 ≤ j := by exact_mod_cast (Nat.succ_le_of_lt hij)
    unfold x
    linarith only [hε,mul_le_mul_of_nonneg_right hs hε.le]
  have hinj : Set.InjOn f ↑S := by
    intro i hi j hj he
    have h₁ := abs_le.mp (hclose i hi)
    have h₂ := abs_le.mp (hclose j hj)
    rw [he] at h₁
    rcases lt_trichotomy i j with hlt | heq | hgt
    · linarith only [h₁.1,h₂.2,sep i j hlt]
    · exact heq
    · linarith only [h₁.2,h₂.1,sep j i hgt]
  have hc : S.card ≤ E.card := card_le_card_of_injOn f (fun i hi => hf i hi) hinj
  simp [S] at hc

end FormalDerivativeElementary
