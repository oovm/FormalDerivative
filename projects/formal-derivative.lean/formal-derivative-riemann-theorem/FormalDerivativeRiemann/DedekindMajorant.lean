import FormalDerivativeRiemann.DedekindLatticeDecay
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# 理想格差分的可和一致控制

原点及移到原点的有限项按核定义单独处理，不在这些位置使用空间导数。
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField NumberField.mixedEmbedding Ideal Filter Metric
open scoped nonZeroDivisors Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K : Type*} [Field K] [NumberField K] (W : LogWeight K) (J : (Ideal (𝓞 K))⁰)

theorem smoothZetaTerm_entire (x : ArchLattice K J) :
    Differentiable ℂ (fun s => smoothZetaTerm W J s x) := by
  by_cases hn : mixedEmbedding.norm x.val = 0
  · simp only [smoothZetaTerm, archZetaKernel, ite_eq_left hn]
    exact differentiable_const _
  let z : ℂ := ((mixedEmbedding.norm x.val / absNorm J.val : ℝ) : ℂ)
  have hz : z ≠ 0 := Complex.ofReal_ne_zero.mpr (div_ne_zero hn
    (Nat.cast_ne_zero.mpr (absNorm_ne_zero_of_nonZeroDivisors J)))
  simp only [smoothZetaTerm, archZetaKernel, ite_eq_right hn]
  exact (differentiable_const _).mul ((differentiable_const _).div
    (differentiable_id.const_cpow (Or.inl hz)) (fun s => Complex.cpow_ne_zero_iff.mpr (Or.inl hz)))

noncomputable def diffTerm (m k : ℕ) (x : ArchLattice K J) (s : ℂ) : ℂ :=
  (latticeDiff K J m)^[k] (smoothZetaTerm W J s) x

theorem diffTerm_entire (m k : ℕ) (x : ArchLattice K J) :
    Differentiable ℂ (diffTerm W J m k x) := by
  induction k generalizing x with
  | zero => exact smoothZetaTerm_entire W J x
  | succ k ih =>
    unfold diffTerm
    simp only [Function.iterate_succ_apply', latticeDiff, residueDiff]
    exact Differentiable.fun_sum fun r _ => (ih x).sub (ih _)

theorem archLattice_finite_ball (B : ℝ) :
    {x : ArchLattice K J | ‖x‖ < B}.Finite := by
  let L := idealLattice K (FractionalIdeal.mk0 K J)
  have hi : (closedBall (0 : mixedSpace K) B ∩ (L : Set (mixedSpace K))).Finite := by
    have : DiscreteTopology L.toAddSubgroup := (inferInstance : DiscreteTopology L)
    exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      Metric.isBounded_closedBall (show IsClosed (L.toAddSubgroup : Set (mixedSpace K)) from AddSubgroup.isClosed_of_discreteTopology)
  apply Set.Finite.of_finite_image (f := fun x : ArchLattice K J => x.val)
    _ Subtype.val_injective.injOn
  refine hi.subset ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨mem_closedBall_zero_iff.mpr (le_of_lt hx), x.property⟩

theorem diffTerm_majorant (m k : ℕ) {A : Set ℂ} (hA : IsCompact A)
    {σ : ℝ} (hσ : ∀ s ∈ A, σ ≤ s.re)
    (hk : (Module.finrank ℚ K : ℝ) < (Module.finrank ℚ K : ℝ) * σ + k) :
    ∃ u : ArchLattice K J → ℝ, Summable u ∧ ∀ x s, s ∈ A → ‖diffTerm W J m k x s‖ ≤ u x := by
  obtain ⟨C,B,hC,h⟩ := smooth_lattice_decay W J m k hA hσ
  let r := -((Module.finrank ℚ K : ℝ) * σ + k)
  have hr : r < -(Module.finrank ℤ (ArchLattice K J) : ℝ) := by
    rw [archLattice_rank]
    exact neg_lt_neg hk
  have hs : Summable (fun x : ArchLattice K J => ‖x‖ ^ r) :=
    ZLattice.summable_norm_rpow (E := mixedSpace K) (idealLattice K (FractionalIdeal.mk0 K J)) r hr
  choose b hb using fun x : ArchLattice K J =>
    hA.exists_bound_of_continuousOn (diffTerm_entire W J m k x).continuous.continuousOn
  let u (x : ArchLattice K J) := if ‖x‖ < B then b x else C * ‖x‖ ^ r
  refine ⟨u, ?_, ?_⟩
  · apply (hs.mul_left C).of_norm_bounded_eventually
    have he : ∀ᶠ x : ArchLattice K J in cofinite, ¬ ‖x‖ < B := by
      simpa only [Filter.eventually_cofinite, not_not] using archLattice_finite_ball J B
    filter_upwards [he] with x hx
    simp only [u, ite_eq_right hx, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ C * ‖x‖ ^ r), le_refl]
  · intro x s hs'
    unfold u
    split
    · exact hb x s hs'
    · exact h x (by order) s hs'

end FormalDerivativeRiemann.Dedekind
