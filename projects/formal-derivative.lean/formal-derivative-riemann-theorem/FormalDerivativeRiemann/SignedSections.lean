import FormalDerivativeRiemann.EulerFromPointBound

/-!
# 有符号真实除子的截面与主除子平移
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

/-- 不在两图交叠的重复副本上记系数。 -/
def OnTruePlaces (D : Place F K →₀ ℤ) : Prop :=
  ∀ P, truePlaceDegree F K P = 0 → D P = 0

theorem finite_signed_sections (hfull : FullConstantField F K) (D : Place F K →₀ ℤ) :
    Module.Finite F (trueRiemannRochSpace F K D) := by
  let _ := finite_effective_sections F hfull (show 0 ≤ D ⊔ 0 from le_sup_right)
  exact Submodule.finiteDimensional_of_le (trueSection_mono F (le_sup_left : D ≤ D ⊔ 0))

theorem true_degree_sub (D E : Place F K →₀ ℤ) :
    trueDegreeOf F K (D-E) = trueDegreeOf F K D - trueDegreeOf F K E := by
  rw [eq_sub_iff_add_eq, ← trueDegreeOf_add, sub_add_cancel]

theorem true_divisor_inv {x : K} (hx : x ≠ 0) :
    trueDivisorFinsupp F K x⁻¹ = -trueDivisorFinsupp F K x := by
  have h := trueDivisorFinsupp_mul F K (inv_ne_zero hx) hx
  have h1 := trueDivisorFinsupp_const F K (one_ne_zero : (1 : F) ≠ 0)
  rw [map_one] at h1
  rw [inv_mul_cancel₀ hx, h1] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- 乘以 x 给出 L(D + div x) 到 L(D) 的线性同构。 -/
noncomputable def principalSectionEquiv (D : Place F K →₀ ℤ) {x : K} (hx : x ≠ 0) :
    trueRiemannRochSpace F K (D + trueDivisorFinsupp F K x) ≃ₗ[F]
      trueRiemannRochSpace F K D := by
  have hmem (E : Place F K →₀ ℤ) (a y : K) (ha : a ≠ 0)
      (hy : y ∈ trueRiemannRochSpace F K (E + trueDivisorFinsupp F K a)) :
      a*y ∈ trueRiemannRochSpace F K E := by
    by_cases h : y = 0
    · rw [h, mul_zero]; exact Submodule.zero_mem _
    apply (mem_trueRiemannRochSpace_iff F K (mul_ne_zero ha h)).mpr
    intro P
    rw [trueDivisorFinsupp_mul F K ha h, Finsupp.add_apply, ← add_assoc]
    exact (mem_trueRiemannRochSpace_iff F K h).mp hy P
  refine { toFun := fun y => ⟨x*y.val, hmem D x _ hx y.property⟩
           invFun := fun z => ⟨x⁻¹*z.val, hmem _ _ _ (inv_ne_zero hx) ?_⟩
           left_inv := fun y => Subtype.ext (inv_mul_cancel_left₀ hx y.val)
           right_inv := fun z => Subtype.ext (mul_inv_cancel_left₀ hx z.val)
           map_add' := fun y z => Subtype.ext (mul_add x y.val z.val)
           map_smul' := fun a y => Subtype.ext (mul_smul_comm a x y.val) }
  rw [true_divisor_inv F K hx, add_neg_cancel_right]
  exact z.property

theorem section_rank_principal (D : Place F K →₀ ℤ) {x : K} (hx : x ≠ 0) :
    Module.finrank F (trueRiemannRochSpace F K (D + trueDivisorFinsupp F K x)) =
      Module.finrank F (trueRiemannRochSpace F K D) :=
  (principalSectionEquiv F K D hx).finrank_eq

theorem true_place_order_full {x : K} (hx : x ≠ 0) {P : Place F K}
    (hp : truePlaceDegree F K P ≠ 0) :
    trueDivisorFinsupp F K x P = placeOrderFull F K P x := by
  rcases P with p | p
  · rw [trueDivisorFinsupp_inl, principalDivisor_eq_placeOrder F K p hx, placeOrderFull_inl]
  · have he : p.asIdeal ∈ (Ideal.span {infinityChartX F K}).primesOver (InfinityIntegers F K) := by
      by_contra h
      exact hp (by rw [truePlaceDegree_inr, ite_eq_right h])
    rw [trueDivisorFinsupp_inr, infinityPartFinsupp_apply, ite_eq_left he,
      infinityPrincipalDivisor_eq_infinityOrder F K p hx, placeOrderFull_inr]

theorem true_uniformizer {P : Place F K} (hp : truePlaceDegree F K P ≠ 0) :
    ∃ x : K, x ≠ 0 ∧ trueDivisorFinsupp F K x P = 1 := by
  have h : ∃ x : K, placeOrderFull F K P x = 1 := by
    rcases P with p | p
    · obtain ⟨t, ht⟩ := exists_uniformizer F K p
      exact ⟨t, ht⟩
    · obtain ⟨t, ht⟩ := exists_uniformizer_infinity F K p
      exact ⟨t, ht⟩
  obtain ⟨x, hx⟩ := h
  have hn : x ≠ 0 := by intro he; rw [he, placeOrderFull_zero] at hx; contradiction
  exact ⟨x, hn, (true_place_order_full F K hn hp).trans hx⟩

end FormalDerivativeRiemann.GeneralFunctionField
