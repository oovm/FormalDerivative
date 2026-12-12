import FormalDerivativeRiemann.ResidueLift
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.AdjoinRoot

/-!
# 同一投影的泛纤维：分出对角线和剩余方向

在 K/k 的幂基上，第二坐标的最小多项式在 K[T] 中分出一次线性因子。
以下分解只在泛点上使用，不把分母在分歧点处当成单位。
-/

namespace FormalDerivativeRiemann.GeneralFunctionField

open Polynomial
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

noncomputable def fiberPolynomial (b : PowerBasis k K) : K[X] :=
  (minpoly k b.gen).map (algebraMap k K)

noncomputable def residualFactor (b : PowerBasis k K) : K[X] :=
  fiberPolynomial b /ₘ (X - C b.gen)

theorem fiber_factorization (b : PowerBasis k K) :
    (X - C b.gen) * residualFactor b = fiberPolynomial b := by
  apply mul_divByMonic_eq_iff_isRoot.mpr
  rw [IsRoot.def, fiberPolynomial, eval_map_algebraMap, minpoly.aeval]

theorem residualFactor_natDegree (b : PowerBasis k K) :
    (residualFactor b).natDegree = Module.finrank k K - 1 := by
  rw [residualFactor, natDegree_divByMonic _ (monic_X_sub_C _), natDegree_X_sub_C,
    fiberPolynomial, natDegree_map, b.natDegree_minpoly, b.finrank]

theorem residualFactor_eval (b : PowerBasis k K) :
    (residualFactor b).eval b.gen = (derivative (fiberPolynomial b)).eval b.gen := by
  rw [← divByMonic_add_X_sub_C_mul_derivative_divByMonic_eq_derivative
    (fiberPolynomial b) b.gen]
  simp [residualFactor]

theorem residualFactor_coprime [Algebra.IsSeparable k K] (b : PowerBasis k K) :
    IsCoprime (X - C b.gen) (residualFactor b) := by
  apply Polynomial.Separable.isCoprime
  rw [fiber_factorization]
  have hs : (minpoly k b.gen).Separable := Algebra.IsSeparable.isSeparable k b.gen
  exact hs.map

theorem residualFactor_eval_ne_zero [Algebra.IsSeparable k K] (b : PowerBasis k K) :
    (residualFactor b).eval b.gen ≠ 0 := by
  obtain ⟨u, v, h⟩ := residualFactor_coprime b
  intro he
  have h' := congrArg (Polynomial.eval b.gen) h
  simp [he] at h'

/-- 以剩余因子取商，次数一的投影也适用（商为零环）。 -/
abbrev ResidualFiber (b : PowerBasis k K) := AdjoinRoot (residualFactor b)

theorem residualFiber_finrank (b : PowerBasis k K) :
    Module.finrank K (ResidualFiber b) = Module.finrank k K - 1 := by
  exact (finrank_quotient_span_eq_natDegree (f := residualFactor b)).trans
    (residualFactor_natDegree b)

/-- 泛纤维上的两路限制。 -/
noncomputable def fiberRestriction (b : PowerBasis k K) :
    K[X] →ₗ[K] K × ResidualFiber b :=
  (aeval b.gen : K[X] →ₐ[K] K).toLinearMap.prod
    (AdjoinRoot.mkₐ (residualFactor b)).toLinearMap

theorem fiberRestriction_apply (b : PowerBasis k K) (f : K[X]) :
    fiberRestriction b f = (f.eval b.gen, AdjoinRoot.mk (residualFactor b) f) := by
  apply Prod.ext
  · change aeval b.gen f = f.eval b.gen
    rw [← eval_map_algebraMap, Algebra.algebraMap_self, Polynomial.map_id]
  · rfl

theorem fiberRestriction_eq_zero_iff [Algebra.IsSeparable k K] (b : PowerBasis k K)
    (f : K[X]) : fiberRestriction b f = 0 ↔ fiberPolynomial b ∣ f := by
  rw [fiberRestriction_apply, Prod.mk_eq_zero, AdjoinRoot.mk_eq_zero,
    ← fiber_factorization, ← IsRoot.def, ← dvd_iff_isRoot]
  exact ⟨fun h => (residualFactor_coprime b).mul_dvd h.1 h.2,
    fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩⟩

theorem fiberRestriction_surjective [Algebra.IsSeparable k K] (b : PowerBasis k K) :
    Function.Surjective (fiberRestriction b) := by
  rintro ⟨x, y⟩
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective (g := residualFactor b) y
  let c := (x - f.eval b.gen) / (residualFactor b).eval b.gen
  refine ⟨f + C c * residualFactor b, ?_⟩
  rw [fiberRestriction_apply, eval_add, eval_mul, eval_C, map_add, map_mul,
    AdjoinRoot.mk_self, mul_zero, add_zero]
  unfold c
  rw [div_mul_cancel₀ _ (residualFactor_eval_ne_zero b), add_sub_cancel]

/-- 泛纤维的 m 重剩余条件；层数增加时只增加 d - 1 个 K 方向。 -/
abbrev ResidualThickening (b : PowerBasis k K) (m : ℕ) :=
  AdjoinRoot (residualFactor b ^ m)

theorem residualThickening_finrank (b : PowerBasis k K) (m : ℕ) :
    Module.finrank K (ResidualThickening b m) = m * (Module.finrank k K - 1) := by
  change Module.finrank K (K[X] ⧸ Ideal.span {residualFactor b ^ m}) = _
  rw [finrank_quotient_span_eq_natDegree, natDegree_pow, residualFactor_natDegree]

theorem residualThickening_step (b : PowerBasis k K) (m : ℕ) :
    Module.finrank K (ResidualThickening b (m+1)) =
      Module.finrank K (ResidualThickening b m) + (Module.finrank k K - 1) := by
  rw [residualThickening_finrank, residualThickening_finrank, Nat.succ_mul]

/-- 乘上对角线因子不会在泛点丢失任何一阶剩余条件。 -/
theorem residual_dvd_mul_diagonal_iff [Algebra.IsSeparable k K] (b : PowerBasis k K)
    (n m : ℕ) (f : K[X]) :
    residualFactor b ^ m ∣ (X - C b.gen) ^ n * f ↔ residualFactor b ^ m ∣ f := by
  have h : IsCoprime (residualFactor b ^ m) ((X - C b.gen) ^ n) :=
    ((residualFactor_coprime b).symm.pow_left).pow_right
  exact ⟨h.dvd_of_dvd_mul_left, fun hd => dvd_mul_of_dvd_right hd _⟩

/-- 可分扩张下实际选择幂基，剩余次数不需额外假设。 -/
theorem exists_residual_fiber (k K : Type*) [Field k] [Field K] [Algebra k K]
    [FiniteDimensional k K] [Algebra.IsSeparable k K] :
    ∃ b : PowerBasis k K, (residualFactor b).eval b.gen ≠ 0 ∧
      Function.Surjective (fiberRestriction b) ∧
      ∀ m : ℕ, Module.finrank K (ResidualThickening b m) = m * (Module.finrank k K - 1) := by
  let b := Field.powerBasisOfFiniteOfSeparable k K
  exact ⟨b, residualFactor_eval_ne_zero b, fiberRestriction_surjective b,
    residualThickening_finrank b⟩

end FormalDerivativeRiemann.GeneralFunctionField
