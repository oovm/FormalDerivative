module

public import FormalDerivativeElementary.DispersedLogMesh
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

public section

/-! The boundary charge of every translated sample is bounded by the number of periods, independently of mesh size. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped Classical

/-- Mark samples near any of the indicated translates of the half-open cut list. -/
@[expose] noncomputable def boundaryHits {α : Type*} (P : Finset α) (y : α → ℝ)
    (N : ℕ) (c : ℕ → ℝ) (L ε : ℝ) (A : Finset ℤ) (x : ℝ) : Finset α :=
  P.filter fun p => ∃ k ∈ A, ∃ i < N, |y p + x - (c i + k*L)| ≤ ε

theorem dispersedMesh.hit_card {α : Type*} {P : Finset α} {y : α → ℝ}
    {N : ℕ} {c : ℕ → ℝ} {L ε : ℝ} (h : dispersedMesh P y N L ε c)
    (hsep : ∀ p ∈ P, ∀ r ∈ P, |y p-y r| ≤ 2*ε → p = r)
    (A : Finset ℤ) (x : ℝ) :
    (boundaryHits P y N c L ε A x).card ≤ A.card := by
  let S := boundaryHits P y N c L ε A x
  have hits : ∀ p ∈ S, ∃ k ∈ A, ∃ i < N, |y p + x - (c i + k*L)| ≤ ε :=
    fun _ hp => (mem_filter.mp hp).2
  choose! k hk i hi hnear using hits
  have hnear' (p) (hp : p ∈ S) : |y p + (x-k p*L) - c (i p)| ≤ ε := by
    rw [show y p + (x-k p*L) - c (i p) = y p + x - (c (i p) + k p*L) by ring]
    exact hnear p hp
  refine card_le_card_of_injOn k (fun p hp => hk p hp) ?_
  intro p hp r hr he
  have hp' : p ∈ P := (mem_filter.mp hp).1
  have hr' : r ∈ P := (mem_filter.mp hr).1
  have ha := hnear' p hp
  have hb := hnear' r hr
  rw [he] at ha
  have heq := h.2.2.2 (i p) (mem_range.mpr (hi p hp)) (i r) (mem_range.mpr (hi r hr))
    p hp' r hr' _ ha hb
  rw [heq] at ha
  rw [abs_le] at ha hb
  exact hsep p hp' r hr' (abs_le.mpr ⟨by linarith,by linarith⟩)

theorem dispersedMesh.hit_weight {α : Type*} {P : Finset α} {y : α → ℝ}
    {N : ℕ} {c : ℕ → ℝ} {L ε : ℝ} (h : dispersedMesh P y N L ε c)
    (hsep : ∀ p ∈ P, ∀ r ∈ P, |y p-y r| ≤ 2*ε → p = r)
    (A : Finset ℤ) (x : ℝ) (ω : α → ℝ) {D : ℝ}
    (hD : 0 ≤ D) (hw : ∀ p ∈ P, ω p ≤ D) :
    ∑ p ∈ boundaryHits P y N c L ε A x, ω p ≤ A.card * D := by
  apply le_trans (sum_le_sum (s := boundaryHits P y N c L ε A x)
    (g := fun _ => D) (fun p hp => hw p (mem_filter.mp hp).1))
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h.hit_card hsep A x)) hD

end FormalDerivativeElementary
