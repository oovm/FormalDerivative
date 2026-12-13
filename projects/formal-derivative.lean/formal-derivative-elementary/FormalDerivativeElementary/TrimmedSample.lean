module

public import FormalDerivativeElementary.TrimmedMeshCover
import Mathlib.Tactic

public section

/-! Pointwise comparison between a Lipschitz weight and the sampled weight off the discarded strips. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped Classical

/-- Expected membership in the trimmed lifted cells, with the weights
sampled at the left endpoints of the untrimmed cells. -/
@[expose] noncomputable def trimmedSample (N n : ℕ) (L ε : ℝ) (c : ℕ → ℝ)
    (W : ℝ → ℝ) (z : ℝ) : ℝ :=
  ∑ i ∈ range N, ∑ k ∈ liftPeriods n, W (c i + k*L) *
    (if z ∈ Set.Icc (c i + ε + k*L) (c (i+1) - ε + k*L) then 1 else 0)

theorem trimmedSample_nonneg (N n : ℕ) (L ε : ℝ) (c : ℕ → ℝ)
    {W : ℝ → ℝ} (hw : ∀ z, 0 ≤ W z) (z : ℝ) :
    0 ≤ trimmedSample N n L ε c W z := by
  unfold trimmedSample
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (hw _) (by split <;> norm_num)

theorem dispersedMesh.sample_lower {α : Type*} {P : Finset α} {y : α → ℝ}
    {N n : ℕ} {L ε x : ℝ} {c : ℕ → ℝ} (h : dispersedMesh P y N L ε c)
    (hN : 0 < N) (hL : 0 < L) (hn : 0 < n) {W : ℝ → ℝ} (hw : ∀ z, 0 ≤ W z)
    (hlip : ∀ u v, |W u - W v| ≤ |u-v|)
    {p : α} (hp : p ∈ P) (hz : |y p + x| ≤ n*L/2)
    (hok : p ∉ boundaryHits P y N c L ε (edgePeriods n) x) :
    W (y p + x) ≤ trimmedSample N n L ε c W (y p + x) + 2*(L/N) := by
  obtain ⟨i,hi,k,hk,hmem,hd⟩ := h.trimmed_cover hN hL hn hp hz hok
  have ha := (abs_le.mp ((hlip _ _).trans hd)).2
  have hb : W (c i + k*L) ≤ trimmedSample N n L ε c W (y p + x) := by
    unfold trimmedSample
    refine le_trans ?_ (single_le_sum (fun j _ => sum_nonneg fun a _ =>
      mul_nonneg (hw _) (by split <;> norm_num)) hi)
    refine le_trans ?_ (single_le_sum (fun a _ => mul_nonneg (hw _) (by split <;> norm_num)) hk)
    simp [hmem]
  linarith only [ha,hb]

end FormalDerivativeElementary
