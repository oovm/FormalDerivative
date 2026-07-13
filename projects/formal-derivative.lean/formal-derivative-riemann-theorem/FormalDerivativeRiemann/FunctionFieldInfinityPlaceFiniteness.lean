import FormalDerivativeRiemann.FunctionFieldPlaceFiniteness
import FormalDerivative.Algebra.FunctionFieldInfinityRelNormFactorization

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 800000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 无穷远图素位的有限纤维

倒数图 `F[X⁻¹]` 与 `F[X]` 同构，故非零底素理想同样有唯一的首一规范化
生成元（以 `degY` 计次数），其上方的无穷远位置类型有限，并且

`infinityDegree Q = basePrimeDegreeY p · inertiaDeg Q p`。

这是把有限位置的按次数 Euler 乘积扩展到包含无穷远位置所需的局部有限性。
-/

namespace FormalDerivativeRiemann
namespace GeneralFunctionField

open Polynomial IsDedekindDomain FormalDerivative Submodule.IsPrincipal
open scoped BigOperators Polynomial RatFunc nonZeroDivisors

variable (F K : Type*) [Field F] [Fintype F] [DecidableEq F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

/-- 无穷远下方基曲线素理想非零。 -/
theorem underInfinityPolynomial_ne_bot (Q : InfinityPlace F K) :
    Q.asIdeal.under ↥(infinityPolynomials F K) ≠ ⊥ :=
  Ideal.under_ne_bot (A := ↥(infinityPolynomials F K)) Q.ne_bot

/-- 无穷远下方基曲线素理想极大。 -/
theorem underInfinityPolynomial_isMaximal (Q : InfinityPlace F K) :
    (Q.asIdeal.under ↥(infinityPolynomials F K)).IsMaximal :=
  Ideal.IsMaximal.of_isMaximal_liesOver
    (p := Q.asIdeal.under ↥(infinityPolynomials F K)) (P := Q.asIdeal)

/-- 无穷远位置到下方素理想的 `primesOver` 元素。 -/
noncomputable def infinityPlaceFiberToPrimesOver
    (p : Ideal ↥(infinityPolynomials F K))
    {Q : InfinityPlace F K} (hQ : Q.asIdeal.under ↥(infinityPolynomials F K) = p) :
    p.primesOver (InfinityIntegers F K) :=
  ⟨Q.asIdeal, Q.isPrime, by rw [← hQ]; infer_instance⟩

/-- 每个下方无穷远素理想上的位置纤维是有限类型。 -/
noncomputable instance fintypeInfinityFiberUnder
    (p : Ideal ↥(infinityPolynomials F K)) [p.IsMaximal] :
    Fintype {Q : InfinityPlace F K // Q.asIdeal.under ↥(infinityPolynomials F K) = p} := by
  classical
  let f : {Q : InfinityPlace F K // Q.asIdeal.under ↥(infinityPolynomials F K) = p}
      → p.primesOver (InfinityIntegers F K) :=
    fun Q => infinityPlaceFiberToPrimesOver F K p Q.2
  apply Fintype.ofInjective f
  intro Q R h
  apply Subtype.ext
  apply HeightOneSpectrum.ext
  exact congrArg Subtype.val h

/-- 无穷远位置次数是底素理想次数的倍数。 -/
theorem basePrimeDegreeY_dvd_infinityDegree (Q : InfinityPlace F K) :
    basePrimeDegreeY F K (Q.asIdeal.under ↥(infinityPolynomials F K)) ∣
      infinityDegree F K Q := by
  rw [infinityDegree_eq_basePrimeDegreeY_mul_inertiaDeg F K Q]
  exact ⟨Q.asIdeal.inertiaDeg ↥(infinityPolynomials F K), rfl⟩

/-- 真正位于无穷远点 `Y = X⁻¹ = 0` 上方的位置有限类型。 -/
noncomputable instance fintypeInfinityOverZero :
    Fintype {Q : InfinityPlace F K // infinityOverZero F K Q} :=
  Fintype.ofEquiv _ (infinityPrimesOverChartXEquivHeightOne F K)

/-- 无穷远位置的次数为正。 -/
theorem infinityDegree_pos_of_overZero (Q : InfinityPlace F K)
    (hQ : infinityOverZero F K Q) : 0 < infinityDegree F K Q := by
  rw [infinityDegree_eq_inertiaDeg F K Q hQ]
  exact Ideal.inertiaDeg_pos (R := ↥(infinityPolynomials F K)) (q := Q.asIdeal)

/-- 无穷远位置集合有限。 -/
theorem finite_setOf_infinityOverZero :
    {Q : InfinityPlace F K | infinityOverZero F K Q}.Finite := by
  classical
  have hset : {Q : InfinityPlace F K | infinityOverZero F K Q}
      = Set.range (fun Q : {Q : InfinityPlace F K // infinityOverZero F K Q} => Q.1) := by
    ext Q
    constructor
    · intro hQ
      exact ⟨⟨Q, hQ⟩, rfl⟩
    · rintro ⟨Q, rfl⟩
      exact Q.2
  rw [hset]
  exact Set.finite_range _

end GeneralFunctionField
end FormalDerivativeRiemann
