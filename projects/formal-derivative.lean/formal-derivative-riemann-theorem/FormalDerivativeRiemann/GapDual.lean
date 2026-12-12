import FormalDerivativeRiemann.SplitQuotient

/-!
# 分解商的对偶与函数域乘法作用
-/

namespace FormalDerivativeRiemann.GeneralFunctionField

open FunctionField FormalDerivative Finset
open scoped Polynomial RatFunc Classical

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

variable (F K : Type*) [Field F] [Fintype F] [DecidableEq F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]


variable {D E : Place F K →₀ ℤ} {P Q : Place F K} {b : ℤ}

/-- 对两组局部截面均取零的线性泛函。 -/
noncomputable def gapDual (P : Place F K) (D : Place F K →₀ ℤ) :
    Submodule F (Module.Dual F K) := (splitSections F K P D).dualAnnihilator

theorem gapDual_rank (hfull : FullConstantField F K) (hd : OnTruePlaces F K D)
    (hp : 0 < truePlaceDegree F K P) (hq : 0 < truePlaceDegree F K Q) (hne : P ≠ Q)
    (hmax : ∀ G, OnTruePlaces F K G → sectionDefect F K G ≤ b)
    (hw : ∃ G, OnTruePlaces F K G ∧ sectionDefect F K G = b) :
    Module.Finite F (gapDual F K P D) ∧
    (Module.finrank F (gapDual F K P D) : ℤ) = b - sectionDefect F K D := by
  obtain ⟨hfin, hr⟩ := split_quotient_rank F K hfull hd hp hq hne hmax hw
  let e := (splitSections F K P D).dualQuotEquivDualAnnihilator
  refine ⟨Module.Finite.of_surjective e.toLinearMap e.surjective, ?_⟩
  rw [gapDual, ← e.finrank_eq, Subspace.dual_finrank_eq]
  exact hr

noncomputable def mulFunctional (φ : Module.Dual F K) : K →ₗ[F] Module.Dual F K where
  toFun x := φ.comp (LinearMap.mulLeft F x)
  map_add' x y := by ext z; simp [add_mul]
  map_smul' c x := by ext z; simp

theorem mulFunctional_apply (φ : Module.Dual F K) (x y : K) :
    mulFunctional F K φ x y = φ (x*y) := rfl

theorem mulFunctional_injective {φ : Module.Dual F K} (hφ : φ ≠ 0) :
    Function.Injective (mulFunctional F K φ) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra hn
  apply hφ
  ext y
  have h := DFunLike.congr_fun hx (x⁻¹*y)
  simpa only [mulFunctional_apply, mul_inv_cancel_left₀ hn, LinearMap.zero_apply] using h

theorem mul_partial_section {x y : K} (S : Set (Place F K))
    (hx : x ∈ trueRiemannRochSpace F K (E-D)) (hy : y ∈ partialSections F K S D) :
    x*y ∈ partialSections F K S E := by
  intro R hr
  have h : orderAtLeast F K R (-((E-D) R)) x := by
    by_cases hz : x = 0
    · exact Or.inl hz
    have hh := (mem_trueRiemannRochSpace_iff F K hz).mp hx R
    exact Or.inr (by omega)
  exact (h.mul (partialSections_apply F K hy hr)).weaken (by rw [Finsupp.sub_apply]; omega)

/-- L(E-D) 乘以在 E 上消失的泛函，落入 D 对应的对偶空间。 -/
theorem mulFunctional_mem {φ : Module.Dual F K} (hφ : φ ∈ gapDual F K P E)
    {x : K} (hx : x ∈ trueRiemannRochSpace F K (E-D)) :
    mulFunctional F K φ x ∈ gapDual F K P D := by
  apply (Submodule.mem_dualAnnihilator _).mpr
  intro y hy
  rw [mulFunctional_apply]
  apply (Submodule.mem_dualAnnihilator _).mp hφ
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hy
  rw [mul_add]
  exact Submodule.mem_sup.mpr ⟨_, mul_partial_section F K _ hx hu,
    _, mul_partial_section F K _ hx hv, rfl⟩

theorem mulFunctional_shift {φ : Module.Dual F K} {x : K} (hx : x ≠ 0)
    (hφ : mulFunctional F K φ x ∈ gapDual F K P D) :
    φ ∈ gapDual F K P (D - trueDivisorFinsupp F K x) := by
  have hi : x⁻¹ ∈ trueRiemannRochSpace F K (D - (D - trueDivisorFinsupp F K x)) := by
    apply (mem_trueRiemannRochSpace_iff F K (inv_ne_zero hx)).mpr
    intro R
    rw [true_divisor_inv F K hx, sub_sub_cancel, Finsupp.neg_apply, add_neg_cancel]
  have h := mulFunctional_mem F K hφ hi
  have he : mulFunctional F K (mulFunctional F K φ x) x⁻¹ = φ := by
    ext y
    rw [mulFunctional_apply, mulFunctional_apply, mul_inv_cancel_left₀ hx]
  rwa [he] at h

end FormalDerivativeRiemann.GeneralFunctionField
