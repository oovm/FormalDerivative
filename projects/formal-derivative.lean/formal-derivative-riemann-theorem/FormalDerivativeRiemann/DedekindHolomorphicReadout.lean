import FormalDerivativeRiemann.DedekindMajorant

/-!
# 正实部半平面上的全纯格点读数

差分阶数取数域次数。对原格与缩放子格同时使用同一个可和上界。
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Metric Filter Topology
open scoped nonZeroDivisors Classical
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K : Type*} [Field K] [NumberField K] (W : LogWeight K) (J : (Ideal (𝓞 K))⁰)

theorem diffTerm_pos_majorant (m : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ∃ u : ArchLattice K J → ℝ, Summable u ∧
      ∀ x z, z ∈ closedBall s (s.re / 2) → ‖diffTerm W J m (Module.finrank ℚ K) x z‖ ≤ u x := by
  apply diffTerm_majorant W J m _ (isCompact_closedBall s _) (σ := s.re / 2)
  · intro z hz
    have h := (Complex.abs_re_le_norm (z-s)).trans (show ‖z-s‖ ≤ s.re / 2 by
      simpa only [mem_closedBall, dist_eq_norm] using hz)
    rw [Complex.sub_re, abs_le] at h
    linarith
  · exact lt_add_of_pos_left _ (mul_pos (Nat.cast_pos.mpr Module.finrank_pos) (half_pos hs))

theorem diffTerm_tsum_differentiable (m : ℕ) {ι : Type*} (e : ι → ArchLattice K J)
    (he : Function.Injective e) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun z => ∑' i, diffTerm W J m (Module.finrank ℚ K) (e i) z) s := by
  obtain ⟨u,hu,h⟩ := diffTerm_pos_majorant W J m hs
  have hd := Complex.differentiableOn_tsum_of_summable_norm
    (F := fun i => diffTerm W J m (Module.finrank ℚ K) (e i)) (hu.comp_injective he)
    (fun i => (diffTerm_entire W J m _ (e i)).differentiableOn)
    (isOpen_ball (x := s) (ε := s.re / 2))
    (fun i z hz => h (e i) z (ball_subset_closedBall hz))
  exact hd.differentiableAt (ball_mem_nhds s (half_pos hs))

theorem smoothDefect_differentiable (m : ℕ) [NeZero m] {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun z => scaleDefect (m ^ Module.finrank ℚ K) m
      ((latticeDiff K J m)^[Module.finrank ℚ K] (smoothZetaTerm W J z))) s := by
  have hu := diffTerm_tsum_differentiable W J m id Function.injective_id hs
  have hv := diffTerm_tsum_differentiable W J m (fun x => m • x)
    (coordinate_nsmul_injective (latticeCoords K J) m) hs
  exact hu.sub (hv.const_mul ((m ^ Module.finrank ℚ K : ℕ) : ℂ))

theorem smoothReadout_differentiable (m : ℕ) [NeZero m] {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (smoothReadout W m (Module.finrank ℚ K)) s := by
  unfold smoothReadout
  apply DifferentiableAt.div_const
  exact DifferentiableAt.fun_sum fun C _ => smoothDefect_differentiable W (inverseRep K C) m hs

end FormalDerivativeRiemann.Dedekind
