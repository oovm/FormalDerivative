import FormalDerivativeRiemann.IntegralMotion

/-!
# 好位置上识别固定点和排除分歧
-/

namespace FormalDerivativeRiemann.GeneralFunctionField

open FunctionField FormalDerivative Finset PowerSeries
open scoped Polynomial RatFunc Classical

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

variable (F K : Type*) [Field F] [Fintype F] [DecidableEq F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

variable {F K} {P : Place F K} {a b : ℤ} {x y : K} {m : ℕ}

open Filter

variable (F K)

theorem placeDegree_dvd_of_fixed (p : FinitePlace F K) (r : ℕ)
    (h : ∀ a : ringOfIntegers F K, a^(Fintype.card F ^ r) - a ∈ p.asIdeal) :
    placeDegree F K p ∣ r := by
  have _ : p.asIdeal.IsMaximal := p.isMaximal
  let _ : Field (ringOfIntegers F K ⧸ p.asIdeal) := Ideal.Quotient.field p.asIdeal
  have _ : Module.Finite F (ringOfIntegers F K ⧸ p.asIdeal) :=
    idealQuotient_finiteDimensional F K p.asIdeal p.ne_bot
  have _ := Module.finite_of_finite F (M := ringOfIntegers F K ⧸ p.asIdeal)
  rw [placeDegree, ← FiniteField.orderOf_frobeniusAlgHom]
  apply orderOf_dvd_of_pow_eq_one
  apply AlgHom.ext
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  have he := (Ideal.Quotient.eq_zero_iff_mem).mpr (h a)
  rw [map_sub, map_pow, sub_eq_zero] at he
  rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, AlgHom.one_apply]
  exact he

theorem not_all_fixed_mod_sq (p : FinitePlace F K) (r : ℕ) (hr : 0 < r) :
    ¬ ∀ a : ringOfIntegers F K, a^(Fintype.card F ^ r) - a ∈ p.asIdeal ^ 2 := by
  intro h
  obtain ⟨a, ha, ha'⟩ := p.asIdeal.exists_mem_pow_notMem_pow_succ p.ne_bot p.isPrime.ne_top 1
  rw [pow_one] at ha
  have hq : 2 ≤ Fintype.card F ^ r := one_lt_pow₀ Fintype.one_lt_card hr.ne'
  have hh := (Ideal.pow_le_pow_right hq : p.asIdeal ^ (Fintype.card F ^ r) ≤ p.asIdeal ^ 2)
    (Ideal.pow_mem_pow ha _)
  exact ha' (by simpa using (p.asIdeal ^ 2).sub_mem hh (h a))

theorem projection_order_iff {r : ℕ} (hr : 0 < r) (p : FinitePlace F K) (n : ℕ) :
    orderAtLeast F K (.inl p) n ((functionFieldX F K)^(Fintype.card F ^ r) -
      functionFieldX F K) ↔ (n : ℤ) ≤ projectionPullback F K r (.inl p) := by
  have he : (functionFieldX F K)^(Fintype.card F ^ r) - functionFieldX F K =
      algebraMap (ringOfIntegers F K) K (projectionElement F K r) := by
    rw [projectionElement, projectionPolynomial, map_sub, map_pow, map_sub, map_pow,
      functionFieldX_eq_algebraMap_X]
  have hn := projectionElement_ne_zero F K hr
  have hin : Function.Injective (algebraMap (ringOfIntegers F K) K) := IsFractionRing.injective _ _
  rw [he, orderAtLeast, or_iff_right ((map_ne_zero_iff _ hin).mpr hn),
    trueDivisorFinsupp_inl, principalDivisor_algebraMap_eq_placeOrder F K p hn,
    placeOrder_algebraMap_eq_multiplicity F K p hn, projectionPullback_inl F K hr]

variable {F K}

theorem cofinite_projection_regular (b : PowerBasis F⟮X⟯ K) :
    ∀ᶠ P : Place F K in cofinite, ∀ p : FinitePlace F K, P = .inl p →
      p.asIdeal.ramificationIdx F[X] = 1 ∧
      ∀ r : ℕ, orderAtLeast F K P 1 ((functionFieldX F K)^(Fintype.card F ^ r) -
        functionFieldX F K) → orderAtLeast F K P 1 (b.gen^(Fintype.card F ^ r) - b.gen) →
        placeDegree F K p ∣ r := by
  filter_upwards [cofinite_all_integral_motion b, cofinite_integral F b.gen] with P h hi
  rintro p rfl
  constructor
  · have hpos : 0 < p.asIdeal.ramificationIdx F[X] := by
      have _ : p.asIdeal.IsPrime := p.isPrime
      exact Ideal.ramificationIdx_pos F[X] p.asIdeal
    by_contra he
    have hd := placeDegree_pos F K p
    have hz := (projection_order_iff F K hd p 2).mpr (by
      rw [projectionPullback_inl_ramification F K hd p (projectionElement_mem F K p dvd_rfl)]
      omega)
    exact not_all_fixed_mod_sq F K p _ hd (h p rfl _ 2 (by decide) le_rfl hz
      (finite_frobenius_error p _ hi dvd_rfl))
  · intro r hz hy
    apply placeDegree_dvd_of_fixed F K p r
    simpa only [pow_one] using h p rfl r 1 le_rfl (by decide) hz hy

end FormalDerivativeRiemann.GeneralFunctionField
