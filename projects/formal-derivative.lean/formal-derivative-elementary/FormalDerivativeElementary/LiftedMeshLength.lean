module

public import FormalDerivativeElementary.LiftedLogDomain
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

public section

/-! The logarithmic cost of trimming is independent of the chosen lifts. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {α : Type*} {P : Finset α} {y : α → ℝ} {N : ℕ} {L ε : ℝ} {c : ℕ → ℝ}

theorem dispersedMesh.lift_length (h : dispersedMesh P y N L ε c) (f : ℕ → ℤ) (r : ℝ) :
    (∑ i ∈ range N, (Real.log (Real.exp (c (i+1) - r + f i * L)) -
      Real.log (Real.exp (c i + r + f i * L)))) = L - N * (2*r) := by
  simp only [Real.log_exp]
  calc
    _ = ∑ i ∈ range N, (c (i+1) - c i - 2*r) := by
      refine sum_congr rfl fun i _ => ?_
      ring
    _ = _ := by
      rw [sum_sub_distrib,sum_range_sub,sum_const,card_range,nsmul_eq_mul,h.1,h.2.1,sub_zero]

theorem dispersedMesh.lift_gap (h : dispersedMesh P y N L ε c) (hL : 0 < L)
    (f : ℕ → ℤ) {i j : ℕ} (hi : i < N) (hj : j < N) (hne : i ≠ j) :
    c (i+1) + f i * L ≤ c j + f j * L ∨ c (j+1) + f j * L ≤ c i + f i * L := by
  by_contra! hbad
  have hN : 0 < N := by omega
  have hp : 0 < L/N/2 := by positivity
  have ha := (h.2.2.1 i hi).1
  have hb := (h.2.2.1 j hj).1
  let x := max (c i + f i * L) (c j + f j * L)
  have hx : x ∈ Set.Ico (c i + f i * L) (c (i+1) + f i * L) :=
    ⟨le_max_left _ _,max_lt (by linarith only [ha,hp]) hbad.1⟩
  have hy : x ∈ Set.Ico (c j + f j * L) (c (j+1) + f j * L) :=
    ⟨le_max_right _ _,max_lt hbad.2 (by linarith only [hb,hp])⟩
  exact hne (h.cell_unique hL hi hj hx hy).1

theorem dispersedMesh.trim_positive (h : dispersedMesh P y N L ε c)
    (hε : 2*ε < L/N/2) (f : ℕ → ℤ) {i : ℕ} (hi : i < N) :
    Real.exp (c i + ε + f i * L) < Real.exp (c (i+1) - ε + f i * L) := by
  exact Real.exp_lt_exp.mpr (by linarith only [hε,(h.2.2.1 i hi).1])

end FormalDerivativeElementary
