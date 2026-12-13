module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

public section

/-! The whole window just before first passage lies in a single vertical strip. Only upward increments need control. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem first_passage_window {F : ℕ → ℝ} {l r w : ℕ} {T U : ℝ}
    (hlr : l ≤ r) (hlo : F l + U < T) (hhi : T ≤ F r)
    (hg : ∀ i j : ℕ, l ≤ i → i ≤ j → j ≤ r → j ≤ i+w+1 → F j - F i ≤ U) :
    ∃ x : ℕ, l ≤ x ∧ x+w < r ∧
      (∀ u ∈ Icc x (x+w), T-U ≤ F u ∧ F u < T) ∧
      (∀ j : ℕ, l ≤ j → T ≤ F j → x+w < j) := by
  classical
  have ex : ∃ j : ℕ, l ≤ j ∧ T ≤ F j := ⟨r,hlr,hhi⟩
  let p := Nat.find ex
  have hp : l ≤ p ∧ T ≤ F p := Nat.find_spec ex
  have hmin (j : ℕ) (hj : l ≤ j) (ht : T ≤ F j) : p ≤ j :=
    Nat.find_min' ex ⟨hj,ht⟩
  have hpr := hmin r hlr hhi
  have hgap : l+w+1 < p := by
    by_contra! h
    linarith only [hg l p le_rfl hp.1 hpr h,hlo,hp.2]
  refine ⟨p-(w+1),by omega,by omega,?_,?_⟩
  · intro u hu
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hu
    constructor
    · linarith only [hg u p (by omega) (by omega) hpr (by omega),hp.2]
    · exact lt_of_not_ge fun he => (show u < p by omega).not_ge (hmin u (by omega) he)
  · intro j hj ht
    have := hmin j hj ht
    omega

end FormalDerivativeElementary
