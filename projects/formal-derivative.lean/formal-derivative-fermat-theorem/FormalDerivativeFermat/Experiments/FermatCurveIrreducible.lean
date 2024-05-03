import FormalDerivativeFermat.Comparison.ConstantDescent
import FormalDerivativeFermat.Experiments.FermatCurveField
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Ideal.Maximal

/-!
# 费马三次曲线在 `K(u)` 上不可约

把 `u^3 + v^3 - 1` 看成 `K(u)` 上关于 `v` 的三次多项式

`v^3 + (u^3 - 1)`。

若有根 `v ∈ K(u)`，则 `v^3 + u^3 = 1`。由 F3 的常数下降，
`v` 与 `u` 都必须是常数，但 `RatFunc.X` 不是常数。因此该三次多项式无根，
从而是不可约的。

这是 F4 中“坐标环是整域”的关键算术输入；从 `K(u)[v]` 的不可约性提升到
`K[u,v]` 的不可约性仍待下一步。
-/

namespace FormalDerivative

open Polynomial

/-- `K(u)` 上的费马三次多项式 `v^3 + (u^3 - 1)`。 -/
noncomputable def fermatCubicOverRatFunc (K : Type*) [Field K] :
    Polynomial (RatFunc K) :=
  Polynomial.X ^ 3 + Polynomial.C ((RatFunc.X : RatFunc K) ^ 3 - 1)

/-- 费马三次多项式在 `K(u)` 中没有根。 -/
theorem fermatCubicOverRatFunc_no_root (K : Type*) [Field K] [DecidableEq K]
    [CharZero K] :
    ∀ v : RatFunc K, ¬ Polynomial.IsRoot (fermatCubicOverRatFunc K) v := by
  intro v hv
  have hv' : v ^ 3 + ((RatFunc.X : RatFunc K) ^ 3 - 1 : RatFunc K) = 0 := by
    simpa [fermatCubicOverRatFunc, Polynomial.eval_add, Polynomial.eval_pow] using hv
  have hsum : v ^ 3 + (RatFunc.X : RatFunc K) ^ 3 = 1 := by
    linear_combination hv'
  by_cases hv0 : v = 0
  · rw [hv0] at hsum
    have ht : (RatFunc.X : RatFunc K) ^ 3 = 1 := by simpa using hsum
    have hp : (Polynomial.X : Polynomial K) ^ 3 = 1 := by
      apply RatFunc.algebraMap_injective (K := K)
      simpa [RatFunc.algebraMap_X] using ht
    have hdeg := congrArg Polynomial.natDegree hp
    simp at hdeg
  · have hsum' : v ^ 3 + (RatFunc.X : RatFunc K) ^ 3 = (1 : RatFunc K) ^ 3 := by
      simpa using hsum
    obtain ⟨⟨q, hq⟩, ⟨r, hr⟩⟩ :=
      ratFunc_fermatTriple_projective_constant (K := K) (n := 3)
        hv0 RatFunc.X_ne_zero one_ne_zero hsum' (by norm_num)
    exact ratFunc_X_not_const (K := K) ⟨r, by simpa using hr⟩

/-- 费马三次多项式在 `K(u)` 上不可约。 -/
theorem fermatCubicOverRatFunc_irreducible (K : Type*) [Field K] [DecidableEq K]
    [CharZero K] :
    Irreducible (fermatCubicOverRatFunc K) := by
  have hdeg : (fermatCubicOverRatFunc K).natDegree = 3 := by
    unfold fermatCubicOverRatFunc
    rw [Polynomial.natDegree_X_pow_add_C]
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [Finset.mem_Icc, hdeg]
    norm_num
  · exact fermatCubicOverRatFunc_no_root K

/-- `K[u][v]` 中的费马三次多项式 `v^3 + (u^3 - 1)`。 -/
noncomputable def fermatCubicOverPolynomial (K : Type*) [Field K] :
    Polynomial (Polynomial K) :=
  Polynomial.X ^ 3 + Polynomial.C ((Polynomial.X : Polynomial K) ^ 3 - 1)

/-- 费马三次多项式在 `K[u][v]` 中是首一的。 -/
theorem fermatCubicOverPolynomial_monic (K : Type*) [Field K] :
    (fermatCubicOverPolynomial K).Monic := by
  unfold fermatCubicOverPolynomial
  exact Polynomial.monic_X_pow_add_C (n := 3)
    (a := (Polynomial.X : Polynomial K) ^ 3 - 1) (by norm_num)

/-- 映射到 `K(u)` 后得到 `fermatCubicOverRatFunc`。 -/
theorem fermatCubicOverPolynomial_map (K : Type*) [Field K] :
    (fermatCubicOverPolynomial K).map (algebraMap (Polynomial K) (RatFunc K)) =
      fermatCubicOverRatFunc K := by
  simp [fermatCubicOverPolynomial, fermatCubicOverRatFunc, RatFunc.algebraMap_X]

/-- 费马三次多项式在 `K[u][v]` 中不可约（Gauss 提升）。 -/
theorem fermatCubicOverPolynomial_irreducible (K : Type*) [Field K]
    [DecidableEq K] [CharZero K] :
    Irreducible (fermatCubicOverPolynomial K) := by
  have hmon := fermatCubicOverPolynomial_monic K
  refine Polynomial.Monic.irreducible_of_irreducible_map
    (algebraMap (Polynomial K) (RatFunc K)) (fermatCubicOverPolynomial K) hmon ?_
  rw [fermatCubicOverPolynomial_map]
  exact fermatCubicOverRatFunc_irreducible K

end FormalDerivative
