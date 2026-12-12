import FormalDerivativeRiemann.DedekindSmoothZeta
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.NormLeOne

/-!
# 支撑在非原点处避开所有坐标退化位置
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem
open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone Filter Topology
open scoped Classical nonZeroDivisors
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {K : Type*} [Field K] [NumberField K] (W : LogWeight K)

theorem LogWeight.finite_reduction :
    ∃ S : Set (unitLattice K), S.Finite ∧ ∀ y : mixedSpace K,
      mixedEmbedding.norm y ≠ 0 → W.val (logMap y) ≠ 0 →
      ∃ l ∈ S, logUnit l • y ∈ fundamentalCone K := by
  let B := (basisUnitLattice K).ofZLatticeBasis ℝ
  obtain ⟨C, hC⟩ := (ZSpan.fundamentalDomain_isBounded B).exists_norm_le
  obtain ⟨R, hR⟩ := W.bounded.exists_norm_le
  let S := {l : unitLattice K | ‖l.val‖ ≤ C + R}
  have hS : S.Finite := by
    apply Set.Finite.of_finite_image (f := fun l : unitLattice K => l.val)
      _ Subtype.val_injective.injOn
    apply (unitLattice_inter_ball_finite K (C + R)).subset
    rintro _ ⟨l, hl, rfl⟩
    exact ⟨l.property, mem_closedBall_zero_iff.mpr hl⟩
  refine ⟨S, hS, ?_⟩
  intro y hy hw
  obtain ⟨u, hu⟩ := exists_unit_smul_mem hy
  let l : unitLattice K := ⟨logEmbedding K (Additive.ofMul u), ⟨Additive.ofMul u, trivial, rfl⟩⟩
  have he : logMap (u • y) = l.val + logMap y := logMap_unit_smul _ hy
  refine ⟨l, ?_, ?_⟩
  · change ‖l.val‖ ≤ C + R
    have h := (norm_sub_le (logMap (u • y)) (logMap y)).trans
      (add_le_add (hC _ hu.1) (hR _ hw))
    rwa [he, add_sub_cancel_right] at h
  · refine ⟨?_, ?_⟩
    · rw [Set.mem_preimage, logMap_unit_smul _ hy, logUnit_spec, ← he]
      exact hu.1
    · change mixedEmbedding.norm (logUnit l • y) ≠ 0
      rwa [norm_unit_smul]

/-- A fixed translate of the cone cannot approach a nonzero point of archimedean norm zero:
dilate that point past the bounded unit section while keeping its norm below one. -/
theorem eventually_outside_unit_cone {x : mixedSpace K} (hx : x ≠ 0)
    (hz : mixedEmbedding.norm x = 0) (u : (𝓞 K)ˣ) :
    ∀ᶠ y in 𝓝 x, u • y ∉ fundamentalCone K := by
  obtain ⟨C, hC⟩ := (isBounded_normLeOne K).exists_norm_le
  have hp : 0 < ‖u • x‖ := norm_pos_iff.mpr (mt (unit_smul_eq_zero u x).mp hx)
  let c := (|C| + 1) / ‖u • x‖
  have hc : 0 < c := by unfold c; positivity
  let g (y : mixedSpace K) := c • (u • y)
  have hg : Continuous g := by
    simp only [g, unitSMul_smul]
    fun_prop
  have h₁ : C < ‖g x‖ := by
    rw [show g x = c • (u • x) from rfl, _root_.norm_smul, Real.norm_eq_abs, abs_of_pos hc,
      show c = (|C| + 1) / ‖u • x‖ from rfl, div_mul_cancel₀ _ hp.ne']
    linarith [le_abs_self C]
  have h₂ : mixedEmbedding.norm (g x) < 1 := by
    simp [g, mixedEmbedding.norm_smul, hz]
  filter_upwards [hg.norm.continuousAt.eventually (lt_mem_nhds h₁),
    ((mixedEmbedding.continuous_norm K).comp hg).continuousAt.eventually (gt_mem_nhds h₂)] with y hy hy' h
  exact (not_le.mpr hy) (hC (g y) ⟨smul_mem_of_mem h hc.ne', le_of_lt hy'⟩)

theorem archZetaKernel_eventually_zero {x : mixedSpace K} (hx : x ≠ 0)
    (hz : mixedEmbedding.norm x = 0) :
    ∀ᶠ y in 𝓝 x, ∀ (J : (Ideal (𝓞 K))⁰) (s : ℂ), archZetaKernel W J s y = 0 := by
  obtain ⟨S, hS, h⟩ := W.finite_reduction
  have he : ∀ᶠ y in 𝓝 x, ∀ l ∈ S, logUnit l • y ∉ fundamentalCone K :=
    hS.eventually_all.mpr fun l _ => eventually_outside_unit_cone hx hz _
  filter_upwards [he] with y hy J s
  by_cases hn : mixedEmbedding.norm y = 0
  · simp [archZetaKernel, hn]
  have hw : W.val (logMap y) = 0 := by
    by_contra hne
    obtain ⟨l, hl, hu⟩ := h y hn hne
    exact hy l hl hu
  simp [archZetaKernel, hw]

end FormalDerivativeRiemann.Dedekind
