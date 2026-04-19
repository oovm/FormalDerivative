import FormalDerivative.Algebra.FunctionFieldInfinityMonogenicLocal
import FormalDerivative.Algebra.FunctionFieldInfinityDiscriminant
import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Adjoin.PowerBasis

/-!
# 倒数图：分歧理想相对范数与单原素判别式（T36）

把 `FunctionFieldDifferentRelNorm.lean`（有限图 `F[X]` 的
「分歧理想相对范数 ↔ 单原素范数/判别式」桥）整体镜像到倒数图
`F[Y]`（`Y = X⁻¹`）：

* `A∞ = ↥(infinityPolynomials F K)`（`≅ F[Y]`），
* `k∞ = ↥(infinityChartField F K)`（`= F(Y)`），
* `B∞ = InfinityIntegers F K`（`A∞` 在 `K` 中的整闭包）。

设 `θ : B∞` 是单原素（`B∞ = A∞[θ]` 且 `K = k∞(θ)`），
`𝔇∞ = differentIdeal A∞ B∞` 是无穷远分歧理想。本文件给出三个结论：

* `map_relNorm_infinityDifferentIdeal_eq_span_norm`：
  `map (algebraMap A∞ k∞) (relNorm A∞ 𝔇∞) = (norm k∞ (aeval θ m'))`，
  其中 `m = minpoly A∞ θ`；
* `map_relNorm_infinityDifferentIdeal_eq_span_discr`：同一理想也等于
  `(discr k∞ (fun i : Fin (minpoly k∞ θ).natDegree => θ ^ i))`；
* `relNorm_infinityDifferentIdeal_eq_span_infinityDiscA_powerBasis`：
  元素层面回推，`relNorm A∞ 𝔇∞ = (infinityDiscA F K (Fin pbA.dim) pbA.basis)`。

证明路线与有限图完全平行（`infinityDifferentIdeal_eq_span_minpoly_deriv`、
`Ideal.relNorm_singleton`、`Algebra.algebraMap_intNorm`、
`minpoly.isIntegrallyClosed_eq_field_fractions'`、`Polynomial.derivative_map`、
`Polynomial.aeval_map_algebraMap`、`Algebra.discr_reindex`、
`Algebra.discr_powerBasis_eq_norm` 与符号自乘消去）。

## 与有限图版本的差异

倒数图的隐性代数实例与 `infinityChart_tower` 只在默认透明度下 defeq，
故开启 `backward.isDefEq.respectTransparency false`，并在需要处按
`FunctionFieldInfinityDiscriminant.lean` 的显式钉法传入实例。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors
open scoped IntermediateField.algebraAdjoinAdjoin
open Polynomial FunctionField

noncomputable section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 800000
set_option linter.unusedSectionVars false
-- 倒数图的隐性代数实例与 `infinityChart_tower` 只在默认透明度下 defeq。
set_option backward.isDefEq.respectTransparency false

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

/-! ## 实例补充 -/

/-- 整数环在 `F[Y]` 上整：`Algebra.intNorm` 的定义需要。 -/
noncomputable local instance infinityIntegersAlgebraIsIntegral :
    Algebra.IsIntegral ↥(infinityPolynomials F K) (InfinityIntegers F K) :=
  IsIntegralClosure.isIntegral_algebra ↥(infinityPolynomials F K) K

/-! ## 极小多项式与求值的对齐（倒数图） -/

/-- 倒数图版本：极小多项式经 `A∞ → k∞` 的像等于域上的极小多项式。 -/
private theorem minpoly_infinityChartField_eq_map
    (θ : InfinityIntegers F K)
    (hint : IsIntegral ↥(infinityPolynomials F K) (θ : K)) :
    minpoly ↥(infinityChartField F K) (θ : K) =
      (minpoly ↥(infinityPolynomials F K) (θ : K)).map
        (algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K)) :=
  @minpoly.isIntegrallyClosed_eq_field_fractions'
    (↥(infinityPolynomials F K)) K inferInstance inferInstance inferInstance
    (inferInstance : Algebra ↥(infinityPolynomials F K) K)
    (↥(infinityChartField F K)) inferInstance
    (inferInstance : Algebra ↥(infinityPolynomials F K) ↥(infinityChartField F K))
    inferInstance inferInstance inferInstance
    (inferInstance : Algebra ↥(infinityChartField F K) K)
    (infinityChart_tower F K) (θ : K) hint

/-- 倒数图版本：极小多项式导数在整数环与域中的求值一致。 -/
private theorem aeval_infinityIntegers_eq_infinityChartField
    (θ : InfinityIntegers F K) :
    (Polynomial.aeval θ (minpoly ↥(infinityPolynomials F K) θ).derivative : K) =
      Polynomial.aeval (θ : K) (minpoly ↥(infinityChartField F K) (θ : K)).derivative := by
  have hint : IsIntegral ↥(infinityPolynomials F K) (θ : K) :=
    (IsIntegralClosure.isIntegral ↥(infinityPolynomials F K) K θ).map (infinityIntegersAlgHom F K)
  have hmp := minpoly_infinityChartField_eq_map F K θ hint
  have hmp2 : minpoly ↥(infinityPolynomials F K) (θ : K) =
      minpoly ↥(infinityPolynomials F K) θ :=
    minpoly.algebraMap_eq (IsFractionRing.injective (InfinityIntegers F K) K) θ
  rw [← aeval_infinityIntegers_cast F K θ (minpoly ↥(infinityPolynomials F K) θ).derivative]
  rw [hmp, hmp2, Polynomial.derivative_map,
    @Polynomial.aeval_map_algebraMap (↥(infinityPolynomials F K))
      (↥(infinityChartField F K)) K
      inferInstance inferInstance inferInstance
      (inferInstance : Algebra ↥(infinityPolynomials F K) ↥(infinityChartField F K))
      (inferInstance : Algebra ↥(infinityChartField F K) K)
      (inferInstance : Algebra ↥(infinityPolynomials F K) K)
      (infinityChart_tower F K) (θ : K)]

/-! ## 范数桥 -/

/-- **相对范数 ↔ 域范数（倒数图）**：无穷远分歧理想经 `A∞ → k∞` 的像等于
`(norm k∞ (aeval θ (minpoly k∞ θ)'))`。 -/
theorem map_relNorm_infinityDifferentIdeal_eq_span_norm
    (θ : InfinityIntegers F K)
    (hmon : (Algebra.adjoin ↥(infinityPolynomials F K) {θ} :
      Subalgebra ↥(infinityPolynomials F K) (InfinityIntegers F K)) = ⊤)
    (hmono : Algebra.adjoin ↥(infinityChartField F K) {(θ : K)} = ⊤) :
    Ideal.map (algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K))
        (Ideal.relNorm ↥(infinityPolynomials F K)
          (differentIdeal ↥(infinityPolynomials F K) (InfinityIntegers F K))) =
      Ideal.span {(Algebra.norm ↥(infinityChartField F K)
        (Polynomial.aeval (θ : K) (minpoly ↥(infinityChartField F K) (θ : K)).derivative))} := by
  have hnorm : algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K)
        (Algebra.intNorm ↥(infinityPolynomials F K) (InfinityIntegers F K)
          (Polynomial.aeval θ (minpoly ↥(infinityPolynomials F K) θ).derivative)) =
      Algebra.norm ↥(infinityChartField F K) (Polynomial.aeval (θ : K)
        (minpoly ↥(infinityChartField F K) (θ : K)).derivative) := by
    rw [Algebra.algebraMap_intNorm (L := K)]
    congr 1
    change (Polynomial.aeval θ (minpoly ↥(infinityPolynomials F K) θ).derivative : K) =
      Polynomial.aeval (θ : K) (minpoly ↥(infinityChartField F K) (θ : K)).derivative
    exact aeval_infinityIntegers_eq_infinityChartField F K θ
  rw [infinityDifferentIdeal_eq_span_minpoly_deriv F K θ hmon hmono,
    Ideal.relNorm_singleton, Ideal.map_span, Set.image_singleton, hnorm]

/-! ## 判别式桥 -/

/-- **相对范数 ↔ 判别式（倒数图）**：无穷远分歧理想经 `A∞ → k∞` 的像等于
单原素幂基的判别式主理想。 -/
theorem map_relNorm_infinityDifferentIdeal_eq_span_discr
    (θ : InfinityIntegers F K)
    (hmon : (Algebra.adjoin ↥(infinityPolynomials F K) {θ} :
      Subalgebra ↥(infinityPolynomials F K) (InfinityIntegers F K)) = ⊤)
    (hmono : Algebra.adjoin ↥(infinityChartField F K) {(θ : K)} = ⊤) :
    Ideal.map (algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K))
        (Ideal.relNorm ↥(infinityPolynomials F K)
          (differentIdeal ↥(infinityPolynomials F K) (InfinityIntegers F K))) =
      Ideal.span {Algebra.discr ↥(infinityChartField F K) (fun i :
          Fin (minpoly ↥(infinityChartField F K) (θ : K)).natDegree =>
          (θ : K) ^ (i : ℕ))} := by
  rw [map_relNorm_infinityDifferentIdeal_eq_span_norm F K θ hmon hmono]
  have hint : IsIntegral ↥(infinityChartField F K) (θ : K) :=
    Algebra.IsIntegral.isIntegral (θ : K)
  let pb : PowerBasis ↥(infinityChartField F K) K :=
    PowerBasis.ofAdjoinEqTop hint hmono
  have hbasis : (pb.basis : Fin (minpoly ↥(infinityChartField F K) (θ : K)).natDegree → K) =
      fun i : Fin (minpoly ↥(infinityChartField F K) (θ : K)).natDegree => (θ : K) ^ (i : ℕ) := by
    funext i
    rw [pb.basis_eq_pow i]
    rfl
  have hdiscr : Algebra.discr ↥(infinityChartField F K)
        (fun i : Fin (minpoly ↥(infinityChartField F K) (θ : K)).natDegree =>
          (θ : K) ^ (i : ℕ)) =
      (-1) ^ (Module.finrank ↥(infinityChartField F K) K *
          (Module.finrank ↥(infinityChartField F K) K - 1) / 2) *
        Algebra.norm ↥(infinityChartField F K)
          (Polynomial.aeval (θ : K)
            (minpoly ↥(infinityChartField F K) (θ : K)).derivative) := by
    have h := Algebra.discr_powerBasis_eq_norm
      (K := ↥(infinityChartField F K)) (L := K) (pb := pb)
    have hgen : pb.gen = (θ : K) := rfl
    rw [hbasis, hgen] at h
    exact h
  rw [hdiscr, Ideal.span_singleton_mul_left_unit (IsUnit.pow _ isUnit_neg_one)]

/-! ## 元素层面回推：整环理想形式 -/

/-- 单原素情形（倒数图）：无穷远分歧理想的相对范数等于（幂基）判别式生成的理想。

证明走元素层面：`relNorm` 是 `(intNorm a)`，在 `k∞` 中
`algebraMap (intNorm a)` 与 `algebraMap (infinityDiscA)` 只差单位 `(-1)^k`，
再用 `algebraMap A∞ k∞` 的单射回推到 `A∞`。 -/
theorem relNorm_infinityDifferentIdeal_eq_span_infinityDiscA_powerBasis
    (θ : InfinityIntegers F K)
    (hmon : (Algebra.adjoin ↥(infinityPolynomials F K) {θ} :
      Subalgebra ↥(infinityPolynomials F K) (InfinityIntegers F K)) = ⊤)
    (hmono : Algebra.adjoin ↥(infinityChartField F K) {(θ : K)} = ⊤) :
    (let pbA : PowerBasis ↥(infinityPolynomials F K) (InfinityIntegers F K) :=
        PowerBasis.ofAdjoinEqTop' (hx := IsIntegralClosure.isIntegral ↥(infinityPolynomials F K) K θ) hmon
     Ideal.relNorm ↥(infinityPolynomials F K)
        (differentIdeal ↥(infinityPolynomials F K) (InfinityIntegers F K)) =
       Ideal.span {infinityDiscA F K (Fin pbA.dim) pbA.basis}) := by
  dsimp only
  set pbA : PowerBasis ↥(infinityPolynomials F K) (InfinityIntegers F K) :=
    PowerBasis.ofAdjoinEqTop' (hx := IsIntegralClosure.isIntegral ↥(infinityPolynomials F K) K θ) hmon
  -- 相对范数是 `intNorm a` 生成的主理想
  have hRn : Ideal.relNorm ↥(infinityPolynomials F K)
        (differentIdeal ↥(infinityPolynomials F K) (InfinityIntegers F K)) =
      Ideal.span {(Algebra.intNorm ↥(infinityPolynomials F K) (InfinityIntegers F K)
        (Polynomial.aeval θ (minpoly ↥(infinityPolynomials F K) θ).derivative))} := by
    rw [infinityDifferentIdeal_eq_span_minpoly_deriv F K θ hmon hmono]
    rw [Ideal.relNorm_singleton]
  -- 元素等式：`intNorm a = (-1)^k * infinityDiscA`
  have hElem : Algebra.intNorm ↥(infinityPolynomials F K) (InfinityIntegers F K)
        (Polynomial.aeval θ (minpoly ↥(infinityPolynomials F K) θ).derivative) =
      (-1) ^ (Module.finrank ↥(infinityChartField F K) K *
          (Module.finrank ↥(infinityChartField F K) K - 1) / 2) *
        infinityDiscA F K (Fin pbA.dim) pbA.basis := by
    apply IsFractionRing.injective ↥(infinityPolynomials F K) ↥(infinityChartField F K)
    simp only [map_mul, map_pow, map_neg, map_one]
    rw [Algebra.algebraMap_intNorm (L := K)]
    -- 整数环求值与域求值的对齐
    have hcast : algebraMap (InfinityIntegers F K) K
          (Polynomial.aeval θ (minpoly ↥(infinityPolynomials F K) θ).derivative) =
        Polynomial.aeval (θ : K) (minpoly ↥(infinityChartField F K) (θ : K)).derivative := by
      change (Polynomial.aeval θ (minpoly ↥(infinityPolynomials F K) θ).derivative : K) =
        Polynomial.aeval (θ : K) (minpoly ↥(infinityChartField F K) (θ : K)).derivative
      exact aeval_infinityIntegers_eq_infinityChartField F K θ
    rw [hcast]
    -- 判别式的像等于幂基族的判别式
    have hdiscrA : algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K)
          (infinityDiscA F K (Fin pbA.dim) pbA.basis) =
        Algebra.discr ↥(infinityChartField F K) (fun i : Fin pbA.dim => (pbA.basis i : K)) := by
      rw [infinityDiscA_spec, Algebra.discr_def]
      rfl
    rw [hdiscrA]
    -- 幂基判别式 = (-1)^k * 域范数
    have hxK : IsIntegral ↥(infinityChartField F K) (θ : K) := Algebra.IsIntegral.isIntegral (θ : K)
    let pbK : PowerBasis ↥(infinityChartField F K) K :=
      PowerBasis.ofAdjoinEqTop hxK hmono
    have hdim : pbA.dim = pbK.dim := by
      rw [show pbA.dim = (minpoly ↥(infinityPolynomials F K) θ).natDegree from rfl,
        show pbK.dim = (minpoly ↥(infinityChartField F K) (θ : K)).natDegree from rfl]
      have hint : IsIntegral ↥(infinityPolynomials F K) (θ : K) :=
        (IsIntegralClosure.isIntegral ↥(infinityPolynomials F K) K θ).map (infinityIntegersAlgHom F K)
      have hmp : minpoly ↥(infinityChartField F K) (θ : K) =
          (minpoly ↥(infinityPolynomials F K) θ).map
            (algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K)) := by
        have hmp2 : minpoly ↥(infinityPolynomials F K) (θ : K) =
            minpoly ↥(infinityPolynomials F K) θ :=
          minpoly.algebraMap_eq (IsFractionRing.injective (InfinityIntegers F K) K) θ
        rw [minpoly_infinityChartField_eq_map F K θ hint, hmp2]
      rw [hmp, Polynomial.natDegree_map_eq_of_injective
        (IsFractionRing.injective ↥(infinityPolynomials F K) ↥(infinityChartField F K))]
    have hgenA : pbA.gen = θ := by
      change (PowerBasis.ofAdjoinEqTop'
        (hx := IsIntegralClosure.isIntegral ↥(infinityPolynomials F K) K θ) hmon).gen = θ
      exact PowerBasis.ofAdjoinEqTop'_gen _ hmon
    have hgenK : pbK.gen = (θ : K) := rfl
    have hfam : (fun i : Fin pbA.dim => (pbA.basis i : K)) =
        pbK.basis ∘ (finCongr hdim) := by
      funext i
      simp only [Function.comp_apply]
      rw [pbA.basis_eq_pow, pbK.basis_eq_pow, hgenA, hgenK]
      simp
    have hdiscr_eq : Algebra.discr ↥(infinityChartField F K)
          (fun i : Fin pbA.dim => (pbA.basis i : K)) =
        Algebra.discr ↥(infinityChartField F K) pbK.basis := by
      rw [hfam]
      simpa using Algebra.discr_reindex ↥(infinityChartField F K) pbK.basis (finCongr hdim).symm
    have hw := Algebra.discr_powerBasis_eq_norm
      (K := ↥(infinityChartField F K)) (L := K) (pb := pbK)
    rw [hgenK] at hw
    rw [hdiscr_eq, hw]
    have hsign : ((-1 : ↥(infinityChartField F K)) ^
          (Module.finrank ↥(infinityChartField F K) K *
            (Module.finrank ↥(infinityChartField F K) K - 1) / 2)) *
        ((-1 : ↥(infinityChartField F K)) ^
          (Module.finrank ↥(infinityChartField F K) K *
            (Module.finrank ↥(infinityChartField F K) K - 1) / 2)) = 1 := by
      rw [← pow_add,
        show Module.finrank ↥(infinityChartField F K) K *
              (Module.finrank ↥(infinityChartField F K) K - 1) / 2 +
            Module.finrank ↥(infinityChartField F K) K *
              (Module.finrank ↥(infinityChartField F K) K - 1) / 2 =
          2 * (Module.finrank ↥(infinityChartField F K) K *
              (Module.finrank ↥(infinityChartField F K) K - 1) / 2) from by omega,
        pow_mul, neg_one_sq, one_pow]
    rw [← mul_assoc, hsign, one_mul]
  rw [hRn, hElem, Ideal.span_singleton_mul_left_unit (IsUnit.pow _ isUnit_neg_one)]

end

end FormalDerivative
