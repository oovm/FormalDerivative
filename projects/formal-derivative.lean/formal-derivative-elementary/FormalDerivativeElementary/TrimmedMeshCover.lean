module

public import FormalDerivativeElementary.DispersedBoundaryLoss
public import FormalDerivativeElementary.LogLiftPeriods
import Mathlib.Tactic

public section

/-! Every unmarked inner sample lies in a trimmed cell, including the seam between periods. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped Classical

theorem dispersedMesh.trimmed_cover {α : Type*} {P : Finset α} {y : α → ℝ}
    {N n : ℕ} {L ε x : ℝ} {c : ℕ → ℝ} (h : dispersedMesh P y N L ε c)
    (hN : 0 < N) (hL : 0 < L) (hn : 0 < n) {p : α} (hp : p ∈ P)
    (hz : |y p + x| ≤ n*L/2)
    (hok : p ∉ boundaryHits P y N c L ε (edgePeriods n) x) :
    ∃ i ∈ range N, ∃ k ∈ liftPeriods n,
      y p + x ∈ Set.Icc (c i + ε + k*L) (c (i+1) - ε + k*L) ∧
      |y p + x - (c i + k*L)| ≤ 2*(L/N) := by
  obtain ⟨k,hk,hk₀,hk₁,hz₀,hz₁⟩ := liftPeriods_cover hL hn hz
  obtain ⟨i,hi,hl,hr⟩ := half_open_cell (c := c) (N := N) (z := y p + x - k*L)
    (by rwa [h.1]) (by rwa [h.2.1])
  have avoid (j : ℕ) (hj : j < N) (a : ℤ) (ha : a ∈ edgePeriods n) :
      ε < |y p + x - (c j + a*L)| :=
    lt_of_not_ge fun he => hok (mem_filter.mpr ⟨hp,a,ha,j,hj,he⟩)
  have ha := avoid i hi k hk₀
  have hb : ε < |y p + x - (c (i+1) + k*L)| := by
    by_cases hj : i+1 < N
    · exact avoid _ hj k hk₀
    · have he : i+1 = N := by omega
      rw [he,h.2.1,show L+k*L = c 0 + ((k+1:ℤ):ℝ)*L by rw [h.1]; push_cast; ring]
      exact avoid 0 hN _ hk₁
  rw [abs_of_nonneg (by linarith only [hl] : 0 ≤ y p + x - (c i + k*L))] at ha
  rw [abs_of_nonpos (by linarith only [hr] : y p + x - (c (i+1) + k*L) ≤ 0)] at hb
  refine ⟨i,mem_range.mpr hi,k,hk,⟨by linarith only [ha],by linarith only [hb]⟩,?_⟩
  rw [abs_of_nonneg (by linarith only [hl] : 0 ≤ y p + x - (c i + k*L))]
  linarith only [hr,(h.2.2.1 i hi).2]

end FormalDerivativeElementary
