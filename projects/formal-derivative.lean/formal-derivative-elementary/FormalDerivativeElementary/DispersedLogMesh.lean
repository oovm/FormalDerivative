module

public import FormalDerivativeElementary.DispersedSampleCuts
import Mathlib.Tactic

public section

/-! Normalize the dispersed cuts by a common translation and control the closing cell. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped Classical

/-- The last endpoint is the first cut of the next period, so dispersion is
required only on the half-open list of cuts. -/
@[expose] def dispersedMesh {α : Type*} (P : Finset α) (y : α → ℝ)
    (N : ℕ) (L ε : ℝ) (c : ℕ → ℝ) : Prop :=
  c 0 = 0 ∧ c N = L ∧
    (∀ i < N, c (i+1) - c i ∈ Set.Icc (L/N/2) (2*(L/N))) ∧
    dispersedCuts P y (range N) c ε

theorem exists_dispersed_mesh {α : Type*} (P : Finset α) (y : α → ℝ)
    {N : ℕ} {L ε : ℝ} (hN : 0 < N) (hL : 0 < L) (hε : 0 < ε)
    (hw : (N:ℝ) * (P.card:ℝ)^2 * (6*ε) ≤ L/N/2) :
    ∃ c : ℕ → ℝ, dispersedMesh P y N L ε c := by
  let d := L / N
  have hd : 0 < d := by unfold d; positivity
  have hNd : (N:ℝ)*d = L := by unfold d; rw [mul_div_cancel₀ _ (by positivity)]
  obtain ⟨u,hu,hs⟩ := choose_dispersed_cuts P y (range N) (fun i => (i:ℝ)*d) hε
    (w := d/2) (by rw [card_range]; exact hw)
  let c := fun i : ℕ => if i < N then u i - u 0 else L
  have hc (i : ℕ) (hi : i < N) : c i = u i - u 0 := ite_eq_left hi
  refine ⟨c,by rw [hc 0 hN,sub_self],ite_eq_right (lt_irrefl N),?_,?_⟩
  · intro i hi
    change c (i+1) - c i ∈ Set.Icc (d/2) (2*d)
    rw [hc i hi]
    have hu₁ := hu i (mem_range.mpr hi)
    by_cases hj : i+1 < N
    · rw [hc _ hj]
      have hu₂ := hu (i+1) (mem_range.mpr hj)
      rw [Nat.cast_add,Nat.cast_one] at hu₂
      constructor <;> linarith only [hd,hu₁.1,hu₁.2,hu₂.1,hu₂.2]
    · have he : i+1 = N := by omega
      have hu₀ := hu 0 (mem_range.mpr hN)
      rw [Nat.cast_zero,zero_mul] at hu₀
      rw [show c (i+1) = L from ite_eq_right hj]
      rw [← he,Nat.cast_add,Nat.cast_one] at hNd
      constructor <;> linarith only [hd,hNd,hu₁.1,hu₁.2,hu₀.1,hu₀.2]
  · intro i hi j hj p hp r hr x ha hb
    rw [hc _ (mem_range.mp hi)] at ha
    rw [hc _ (mem_range.mp hj)] at hb
    refine hs i hi j hj p hp r hr (x + u 0) ?_ ?_
    · rwa [show y p + (x + u 0) - u i = y p + x - (u i - u 0) by ring]
    · rwa [show y r + (x + u 0) - u j = y r + x - (u j - u 0) by ring]

end FormalDerivativeElementary
