import FormalDerivative.Algebra.FunctionFieldMonogenicLocal
import FormalDerivative.Algebra.FunctionFieldDiscriminant
import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Adjoin.PowerBasis

/-!
# 分歧理想相对范数与单原素判别式（函数域 abc 的 `hdeg` 缺口 · 第一座桥）

设 `A = F[X]`、`B = ringOfIntegers F K`（`K` 中的整闭包），
`𝔇 = differentIdeal F[X] B` 是分歧理想，`θ : B` 是单原素生成元
（`B = A[θ]` 且 `K = F(X)(θ)`）。

本文件用 Mathlib 的相对理想范数 `Ideal.relNorm` 把「分歧理想经 `F[X] → F⟮X⟯` 的像」
显式写成单元素主理想，并把其中的域范数 `Algebra.norm` 换成判别式 `Algebra.discr`：

* `map_relNorm_differentIdeal_eq_span_norm`：
  `map (algebraMap F[X] F⟮X⟯) (relNorm F[X] 𝔇) = (norm F⟮X⟯ (aeval θ m'))`，
  其中 `m = minpoly F[X] θ`；
* `map_relNorm_differentIdeal_eq_span_discr`：同一理想也等于
  `(discr F⟮X⟯ (fun i : Fin (minpoly F⟮X⟯ θ).natDegree => θ ^ i))`。

证明路线：

1. `differentIdeal_eq_span_minpoly_deriv` 把 `𝔇` 写成 `(aeval θ m')`；
2. `Ideal.relNorm_singleton` 把相对范数写成 `(intNorm (aeval θ m'))`；
3. `Algebra.algebraMap_intNorm` 把 `intNorm` 的像换成域范数 `Algebra.norm`；
4. `minpoly.isIntegrallyClosed_eq_field_fractions'`、`Polynomial.derivative_map` 与
   `Polynomial.aeval_map_algebraMap` 对齐两边的求值；
5. 判别式一侧用 `Algebra.discr_powerBasis_eq_norm`（幂基 `1, θ, …, θ^(n-1)`）与
   「单位倍不改变主理想」`Ideal.span_singleton_mul_left_unit` 去掉 `(-1)^k`。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors
open Polynomial FunctionField

noncomputable section

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 800000

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

/-! ## 实例补充 -/

/-- 整数环在 `F[X]` 上有限：`Ideal.relNorm` 与 `Algebra.intNorm` 需要的实例。 -/
noncomputable local instance functionFieldIntegersModuleFinite :
    Module.Finite F[X] (ringOfIntegers F K) :=
  IsIntegralClosure.finite F[X] F⟮X⟯ K (ringOfIntegers F K)

/-- 整数环在 `F[X]` 上整：`Algebra.intNorm` 的定义需要。 -/
noncomputable local instance functionFieldIntegersAlgebraIsIntegral :
    Algebra.IsIntegral F[X] (ringOfIntegers F K) :=
  IsIntegralClosure.isIntegral_algebra F[X] K

/-! ## 范数桥 -/

/-- **相对范数 ↔ 域范数**：分歧理想经 `F[X] → F⟮X⟯` 的像等于
`(norm F⟮X⟯ (aeval θ (minpoly F⟮X⟯ θ)'))`。 -/
theorem map_relNorm_differentIdeal_eq_span_norm
    (θ : ringOfIntegers F K)
    (hmon : (Algebra.adjoin F[X] {θ} : Subalgebra F[X] (ringOfIntegers F K)) = ⊤)
    (hmono : Algebra.adjoin F⟮X⟯ {(θ : K)} = ⊤) :
    Ideal.map (algebraMap F[X] F⟮X⟯)
        (Ideal.relNorm F[X] (differentIdeal F[X] (ringOfIntegers F K))) =
      Ideal.span {(Algebra.norm F⟮X⟯
        (Polynomial.aeval (θ : K) (minpoly F⟮X⟯ (θ : K)).derivative))} := by
  have hnorm : algebraMap F[X] F⟮X⟯
        (Algebra.intNorm F[X] (ringOfIntegers F K)
          (Polynomial.aeval θ (minpoly F[X] θ).derivative)) =
      Algebra.norm F⟮X⟯ (Polynomial.aeval (θ : K)
        (minpoly F⟮X⟯ (θ : K)).derivative) := by
    rw [Algebra.algebraMap_intNorm (L := K)]
    congr 1
    -- `(aeval θ (minpoly F[X] θ)' : K) = aeval (θ:K) (minpoly F[X] θ)'`
    have hint : IsIntegral F[X] (θ : K) :=
      (IsIntegralClosure.isIntegral F[X] K θ).map (integersAlgHom F K)
    have hmp : minpoly F⟮X⟯ (θ : K) =
        (minpoly F[X] (θ : K)).map (algebraMap F[X] F⟮X⟯) :=
      minpoly.isIntegrallyClosed_eq_field_fractions' F⟮X⟯ hint
    have hmp2 : minpoly F[X] (θ : K) = minpoly F[X] θ :=
      minpoly.algebraMap_eq (IsFractionRing.injective (ringOfIntegers F K) K) θ
    change (Polynomial.aeval θ (minpoly F[X] θ).derivative : K) =
      Polynomial.aeval (θ : K) (minpoly F⟮X⟯ (θ : K)).derivative
    rw [← aeval_integers_cast F K θ (minpoly F[X] θ).derivative]
    rw [hmp, hmp2, Polynomial.derivative_map, Polynomial.aeval_map_algebraMap F⟮X⟯]
  rw [differentIdeal_eq_span_minpoly_deriv F K θ hmon hmono,
    Ideal.relNorm_singleton, Ideal.map_span, Set.image_singleton, hnorm]

/-! ## 判别式桥 -/

/-- **相对范数 ↔ 判别式**：分歧理想经 `F[X] → F⟮X⟯` 的像等于单原素幂基的判别式主理想。 -/
theorem map_relNorm_differentIdeal_eq_span_discr
    (θ : ringOfIntegers F K)
    (hmon : (Algebra.adjoin F[X] {θ} : Subalgebra F[X] (ringOfIntegers F K)) = ⊤)
    (hmono : Algebra.adjoin F⟮X⟯ {(θ : K)} = ⊤) :
    Ideal.map (algebraMap F[X] F⟮X⟯)
        (Ideal.relNorm F[X] (differentIdeal F[X] (ringOfIntegers F K))) =
      Ideal.span {Algebra.discr F⟮X⟯ (fun i : Fin (minpoly F⟮X⟯ (θ : K)).natDegree =>
        (θ : K) ^ (i : ℕ))} := by
  rw [map_relNorm_differentIdeal_eq_span_norm F K θ hmon hmono]
  have hint : IsIntegral F⟮X⟯ (θ : K) := Algebra.IsIntegral.isIntegral (θ : K)
  let pb : PowerBasis F⟮X⟯ K := PowerBasis.ofAdjoinEqTop hint hmono
  have hbasis : (pb.basis : Fin (minpoly F⟮X⟯ (θ : K)).natDegree → K) =
      fun i : Fin (minpoly F⟮X⟯ (θ : K)).natDegree => (θ : K) ^ (i : ℕ) := by
    funext i
    rw [pb.basis_eq_pow i]
    rfl
  have hdiscr : Algebra.discr F⟮X⟯
        (fun i : Fin (minpoly F⟮X⟯ (θ : K)).natDegree => (θ : K) ^ (i : ℕ)) =
      (-1) ^ (Module.finrank F⟮X⟯ K * (Module.finrank F⟮X⟯ K - 1) / 2) *
        Algebra.norm F⟮X⟯
          (Polynomial.aeval (θ : K) (minpoly F⟮X⟯ (θ : K)).derivative) := by
    have h := Algebra.discr_powerBasis_eq_norm (K := F⟮X⟯) (L := K) (pb := pb)
    have hgen : pb.gen = (θ : K) := rfl
    rw [hbasis, hgen] at h
    exact h
  rw [hdiscr, Ideal.span_singleton_mul_left_unit (IsUnit.pow _ isUnit_neg_one)]

/-! ## 元素层面回推：整环理想形式 -/

/-- 单原素情形：分歧理想的相对范数等于（幂基）判别式生成的理想。

证明走元素层面：`relNorm` 是 `(intNorm a)`，在 `F⟮X⟯` 中
`algebraMap (intNorm a)` 与 `algebraMap (discA)` 只差单位 `(-1)^k`，
再用 `algebraMap F[X] F⟮X⟯` 的单射回推到 `F[X]`。 -/
theorem relNorm_differentIdeal_eq_span_discA_powerBasis
    (θ : ringOfIntegers F K)
    (hmon : (Algebra.adjoin F[X] {θ} : Subalgebra F[X] (ringOfIntegers F K)) = ⊤)
    (hmono : Algebra.adjoin F⟮X⟯ {(θ : K)} = ⊤) :
    (let pbA : PowerBasis F[X] (ringOfIntegers F K) :=
        PowerBasis.ofAdjoinEqTop' (hx := IsIntegralClosure.isIntegral F[X] K θ) hmon
     Ideal.relNorm F[X] (differentIdeal F[X] (ringOfIntegers F K)) =
       Ideal.span {discA F K (Fin pbA.dim) pbA.basis}) := by
  dsimp only
  set pbA : PowerBasis F[X] (ringOfIntegers F K) :=
    PowerBasis.ofAdjoinEqTop' (hx := IsIntegralClosure.isIntegral F[X] K θ) hmon
  -- 相对范数是 `intNorm a` 生成的主理想
  have hRn : Ideal.relNorm F[X] (differentIdeal F[X] (ringOfIntegers F K)) =
      Ideal.span {Algebra.intNorm F[X] (ringOfIntegers F K) (Polynomial.aeval θ (minpoly F[X] θ).derivative)} := by
    rw [differentIdeal_eq_span_minpoly_deriv F K θ hmon hmono]
    rw [Ideal.relNorm_singleton]
  -- 元素等式：`intNorm a = (-1)^k * discA`
  have hElem : Algebra.intNorm F[X] (ringOfIntegers F K)
        (Polynomial.aeval θ (minpoly F[X] θ).derivative) =
      (-1) ^ (Module.finrank F⟮X⟯ K * (Module.finrank F⟮X⟯ K - 1) / 2) *
        discA F K (Fin pbA.dim) pbA.basis := by
    apply IsFractionRing.injective F[X] F⟮X⟯
    simp only [map_mul, map_pow, map_neg, map_one]
    rw [Algebra.algebraMap_intNorm (L := K)]
    -- 整数环求值与域求值的对齐
    have hcast : algebraMap (ringOfIntegers F K) K
          (Polynomial.aeval θ (minpoly F[X] θ).derivative) =
        Polynomial.aeval (θ : K) (minpoly F⟮X⟯ (θ : K)).derivative := by
      have hint : IsIntegral F[X] (θ : K) :=
        (IsIntegralClosure.isIntegral F[X] K θ).map (integersAlgHom F K)
      have hmp : minpoly F⟮X⟯ (θ : K) =
          (minpoly F[X] (θ : K)).map (algebraMap F[X] F⟮X⟯) :=
        minpoly.isIntegrallyClosed_eq_field_fractions' F⟮X⟯ hint
      have hmp2 : minpoly F[X] (θ : K) = minpoly F[X] θ :=
        minpoly.algebraMap_eq (IsFractionRing.injective (ringOfIntegers F K) K) θ
      change (Polynomial.aeval θ (minpoly F[X] θ).derivative : K) =
        Polynomial.aeval (θ : K) (minpoly F⟮X⟯ (θ : K)).derivative
      rw [← aeval_integers_cast F K θ (minpoly F[X] θ).derivative]
      rw [hmp, hmp2, Polynomial.derivative_map, Polynomial.aeval_map_algebraMap F⟮X⟯]
    rw [hcast]
    -- 判别式的像等于幂基族的判别式
    have hdiscrA : algebraMap F[X] F⟮X⟯ (discA F K (Fin pbA.dim) pbA.basis) =
        Algebra.discr F⟮X⟯ (fun i : Fin pbA.dim => (pbA.basis i : K)) := by
      rw [discA_spec, Algebra.discr_def]
      rfl
    rw [hdiscrA]
    -- 幂基判别式 = (-1)^k * 域范数
    have hxK : IsIntegral F⟮X⟯ (θ : K) := Algebra.IsIntegral.isIntegral (θ : K)
    let pbK : PowerBasis F⟮X⟯ K := PowerBasis.ofAdjoinEqTop hxK hmono
    have hdim : pbA.dim = pbK.dim := by
      rw [show pbA.dim = (minpoly F[X] θ).natDegree from rfl,
        show pbK.dim = (minpoly F⟮X⟯ (θ : K)).natDegree from rfl]
      have hint : IsIntegral F[X] (θ : K) :=
        (IsIntegralClosure.isIntegral F[X] K θ).map (integersAlgHom F K)
      have hmp : minpoly F⟮X⟯ (θ : K) =
          (minpoly F[X] θ).map (algebraMap F[X] F⟮X⟯) := by
        have hmp2 : minpoly F[X] (θ : K) = minpoly F[X] θ :=
          minpoly.algebraMap_eq (IsFractionRing.injective (ringOfIntegers F K) K) θ
        rw [minpoly.isIntegrallyClosed_eq_field_fractions' F⟮X⟯ hint, hmp2]
      rw [hmp, Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective F[X] F⟮X⟯)]
    have hgenA : pbA.gen = θ := by
      change (PowerBasis.ofAdjoinEqTop' (hx := IsIntegralClosure.isIntegral F[X] K θ) hmon).gen = θ
      exact PowerBasis.ofAdjoinEqTop'_gen _ hmon
    have hgenK : pbK.gen = (θ : K) := rfl
    have hfam : (fun i : Fin pbA.dim => (pbA.basis i : K)) =
        pbK.basis ∘ (finCongr hdim) := by
      funext i
      simp only [Function.comp_apply]
      rw [pbA.basis_eq_pow, pbK.basis_eq_pow, hgenA, hgenK]
      simp
    have hdiscr_eq : Algebra.discr F⟮X⟯ (fun i : Fin pbA.dim => (pbA.basis i : K)) =
        Algebra.discr F⟮X⟯ pbK.basis := by
      rw [hfam]
      simpa using Algebra.discr_reindex F⟮X⟯ pbK.basis (finCongr hdim).symm
    have hw := Algebra.discr_powerBasis_eq_norm (K := F⟮X⟯) (L := K) (pb := pbK)
    rw [hgenK] at hw
    rw [hdiscr_eq, hw]
    have hsign : ((-1 : F⟮X⟯) ^
          (Module.finrank F⟮X⟯ K * (Module.finrank F⟮X⟯ K - 1) / 2)) *
        ((-1 : F⟮X⟯) ^
          (Module.finrank F⟮X⟯ K * (Module.finrank F⟮X⟯ K - 1) / 2)) = 1 := by
      rw [← pow_add,
        show Module.finrank F⟮X⟯ K * (Module.finrank F⟮X⟯ K - 1) / 2 +
            Module.finrank F⟮X⟯ K * (Module.finrank F⟮X⟯ K - 1) / 2 =
          2 * (Module.finrank F⟮X⟯ K * (Module.finrank F⟮X⟯ K - 1) / 2) from by omega,
        pow_mul, neg_one_sq, one_pow]
    rw [← mul_assoc, hsign, one_mul]
  rw [hRn, hElem, Ideal.span_singleton_mul_left_unit (IsUnit.pow _ isUnit_neg_one)]

end

end FormalDerivative
