import FormalDerivativeRiemann.GapDualSup

/-!
# 由相交维数得到对偶泛函的比例关系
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

theorem negative_section_rank (h : trueDegreeOf F K D < 0) :
    Module.finrank F (trueRiemannRochSpace F K D) = 0 := by
  have he : trueRiemannRochSpace F K D = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    change x = 0
    by_contra hn
    have ht : 0 ≤ D + trueDivisorFinsupp F K x :=
      (mem_trueRiemannRochSpace_iff F K hn).mp hx
    have hu := trueDegreeOf_nonneg F K ht
    rw [trueDegreeOf_add, trueDegreeOf_trueDivisorFinsupp F K hn] at hu
    omega
  rw [he, finrank_bot]

theorem mulFunctional_rank (φ : Module.Dual F K) (hφ : φ ≠ 0) (L : Submodule F K) :
    Module.finrank F (L.map (mulFunctional F K φ)) = Module.finrank F L :=
  (L.equivMapOfInjective (mulFunctional F K φ) (mulFunctional_injective F K hφ)).finrank_eq.symm

/-- 任意两个非零泛函都由函数域乘法联系。令 R 的次数趋于负无穷，
两个像的维数之和增长速度是容纳它们的 W(R) 的两倍。 -/
theorem gapDual_proportional (hfull : FullConstantField F K)
    (hd : OnTruePlaces F K D) (he : OnTruePlaces F K E)
    (hp : 0 < truePlaceDegree F K P) (hq : 0 < truePlaceDegree F K Q) (hne : P ≠ Q)
    (hmax : ∀ G, OnTruePlaces F K G → sectionDefect F K G ≤ b)
    (hw : ∃ G, OnTruePlaces F K G ∧ sectionDefect F K G = b)
    {φ ψ : Module.Dual F K} (hφ : φ ∈ gapDual F K P E) (hnφ : φ ≠ 0)
    (hψ : ψ ∈ gapDual F K P D) (hnψ : ψ ≠ 0) :
    ∃ x : K, x ≠ 0 ∧ mulFunctional F K φ x = ψ := by
  obtain ⟨H, ht, hh⟩ := exists_degree_one_divisor F K hfull
  let n := (3*b - trueDegreeOf F K E - trueDegreeOf F K D).toNat + 1
  let R := (0 : Place F K →₀ ℤ) - n • H
  have hr : OnTruePlaces F K R := by
    intro S hs
    simp [R, ht S hs]
  have hdeg : trueDegreeOf F K R = -(n : ℤ) := by
    rw [show R = 0 - n • H from rfl, true_degree_sub, trueDegreeOf_zero,
      trueDegreeOf_nsmul_graph, hh, mul_one, zero_sub]
  obtain ⟨hf, hs⟩ := gapDual_rank F K hfull hr hp hq hne hmax hw
  rw [sectionDefect, negative_section_rank F K (D := R) (by unfold n at hdeg; omega)] at hs
  let U := (trueRiemannRochSpace F K (E-R)).map (mulFunctional F K φ)
  let V := (trueRiemannRochSpace F K (D-R)).map (mulFunctional F K ψ)
  have hu : U ≤ gapDual F K P R := by
    rintro _ ⟨x, hx, rfl⟩
    exact mulFunctional_mem F K hφ hx
  have hv : V ≤ gapDual F K P R := by
    rintro _ ⟨x, hx, rfl⟩
    exact mulFunctional_mem F K hψ hx
  let _ := finite_signed_sections F K hfull (E-R)
  let _ := finite_signed_sections F K hfull (D-R)
  have hne' : (U ⊓ V : Submodule F (Module.Dual F K)) ≠ ⊥ := by
    intro hz
    have h := Submodule.finrank_sup_add_finrank_inf_eq U V
    rw [hz, finrank_bot, add_zero] at h
    have hl := Submodule.finrank_mono (sup_le hu hv)
    rw [h] at hl
    unfold U V at hl
    rw [mulFunctional_rank F K φ hnφ, mulFunctional_rank F K ψ hnψ] at hl
    have h1 := hmax _ (onTrue_sub F K he hr)
    have h2 := hmax _ (onTrue_sub F K hd hr)
    rw [sectionDefect, true_degree_sub] at h1 h2
    have hn : 3*b - trueDegreeOf F K E - trueDegreeOf F K D < (n : ℤ) := by
      unfold n; omega
    omega
  obtain ⟨f, ⟨⟨u, _, hu'⟩, ⟨v, _, hv'⟩⟩, hf'⟩ := (Submodule.ne_bot_iff _).mp hne'
  have hu0 : u ≠ 0 := by rintro rfl; exact hf' (hu'.symm.trans (map_zero _))
  have hv0 : v ≠ 0 := by rintro rfl; exact hf' (hv'.symm.trans (map_zero _))
  refine ⟨u/v, div_ne_zero hu0 hv0, ?_⟩
  ext z
  have h := DFunLike.congr_fun (hu'.trans hv'.symm) (v⁻¹*z)
  rw [mulFunctional_apply, mulFunctional_apply, mul_inv_cancel_left₀ hv0] at h
  rw [mulFunctional_apply, div_eq_mul_inv, mul_assoc]
  exact h

end FormalDerivativeRiemann.GeneralFunctionField
