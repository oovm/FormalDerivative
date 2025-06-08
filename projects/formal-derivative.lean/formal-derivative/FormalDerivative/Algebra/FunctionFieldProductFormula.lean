import FormalDerivative.Algebra.FunctionFieldInfinityNorm
import FormalDerivative.Algebra.FunctionFieldComplete
import FormalDerivative.Algebra.FunctionFieldNorm
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict

/-!
# 函数域乘积公式：图表相容与下降公式

设 `K / F(X)` 是有限可分函数域，`y = X⁻¹`。

上一批文件分别证明了两个图表上的“范数–次数”公式：

* 有限图 `F[X]`：`principalDivisorDegree r = natDegree (intNorm r)`；
* 倒数图 `F[y]`：`infinityPrincipalDivisorDegree s = degY (intNorm_y s)`。

本文件补上乘积公式所需的图表相容层：

1. **图表间范数相容**：`intNorm` 与域范数一致；两个图表的域范数经
   `F⟮X⟯ ≅ F(x⁻¹)` 相互搬运。由此得到跨图表的范数乘法关系
   （`algebraMap_intNorm_y_eq_mul`）。
2. **下降公式**：`N ∈ F[X]` 的反转多项式 `Ninf ∈ F[y]` 满足
   `algebraMap Ninf = y ^ natDegree N * algebraMap N`；`Ninf` 在 `y = 0` 处不为零。

## 关于 `fullPrincipalDivisorDegree`

`FunctionFieldComplete.lean` 中的 `fullPrincipalDivisorDegree` 是**两个图表的次数之和**
（`FinitePlace` 与整个倒数图的 `HeightOneSpectrum`）。由于 `X = 0` 与 `X = ∞` 之外的位置
在两个图表中各被数一次，它并不等于主除子的总次数；真正的无穷远部分只取 `(y)` 之上的位置。
本文件只负责单元素（非整）的图表相容，乘积公式的最终装配见后续文件。
-/

namespace FormalDerivative

open Polynomial FunctionField
open scoped Polynomial RatFunc nonZeroDivisors IntermediateField.algebraAdjoinAdjoin Classical
open Submodule.IsPrincipal

noncomputable section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 2000000

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

/-- 函数域在 `F[X]` 上挠自由（供 `intNorm` 与域范数互化使用）。 -/
local instance productFormula_k_torsionFree : Module.IsTorsionFree (Polynomial F) K where
  isSMulRegular r hr m₁ m₂ hm := by
    have hinj : Function.Injective (algebraMap F[X] K) := FunctionField.algebraMap_injective F K
    have hr0 : algebraMap (Polynomial F) K r ≠ 0 := by
      simpa using hinj.ne hr.ne_zero
    have h : algebraMap (Polynomial F) K r * m₁ = algebraMap (Polynomial F) K r * m₂ := by
      simpa [Algebra.smul_def] using hm
    exact mul_left_cancel₀ hr0 h

/-- 有限图整数环在 `F[X]` 上挠自由（供 `intNorm` 使用）。 -/
local instance productFormula_x_torsionFree :
    Module.IsTorsionFree (Polynomial F) (ringOfIntegers F K) :=
  Subalgebra.instIsTorsionFree (ringOfIntegers F K)

/-! ## 图表等价的环同构

`F⟮X⟯`（标准图表域）与 `infinityChartField = F(x⁻¹)` 是 `K` 的同一个子域，
沿 `X ↦ x⁻¹` 的等价把两个图表的域范数互相搬运。 -/

/-- `F⟮X⟯ ≅ F(x⁻¹)` 作为环的等价（与到 `K` 的映射相容）。 -/
noncomputable def infinityChartRingEquiv : F⟮X⟯ ≃+* ↥(infinityChartField F K) :=
  (standardChartAlgEquiv F K).toRingEquiv.trans
    (IntermediateField.equivOfEq (infinityChartField_eq_standard F K)).symm.toRingEquiv

/-- 上述环等价与到 `K` 的代数映射相容。 -/
theorem infinityChartRingEquiv_commutes :
    RingHom.comp (algebraMap ↥(infinityChartField F K) K) (infinityChartRingEquiv F K) =
      algebraMap F⟮X⟯ K := by
  have hrefl : (↑(RingEquiv.refl K) : K →+* K) = RingHom.id K := rfl
  have he : RingHom.comp (algebraMap ↥(infinityChartField F K) K)
      (infinityChartRingEquiv F K) =
      RingHom.comp ↑(RingEquiv.refl K) (algebraMap F⟮X⟯ K) := by
    rw [hrefl, RingHom.id_comp]
    apply IsFractionRing.ringHom_ext (A := Polynomial F)
    intro p
    rw [RingHom.comp_apply]
    have h1 : (↑(infinityChartRingEquiv F K) : F⟮X⟯ →+* ↥(infinityChartField F K))
        (algebraMap F[X] F⟮X⟯ p)
        = (IntermediateField.equivOfEq (infinityChartField_eq_standard F K)).symm
            ((standardChartAlgEquiv F K) (algebraMap F[X] F⟮X⟯ p)) := rfl
    rw [h1]
    have h2 : algebraMap ↥(infinityChartField F K) K
        ((IntermediateField.equivOfEq (infinityChartField_eq_standard F K)).symm
          ((standardChartAlgEquiv F K) (algebraMap F[X] F⟮X⟯ p)))
        = algebraMap ↥(standardChartField F K) K
          ((standardChartAlgEquiv F K) (algebraMap F[X] F⟮X⟯ p)) := rfl
    rw [h2]
    exact RingHom.congr_fun (standardChart_algebraMap_comp F K) (algebraMap F[X] F⟮X⟯ p)
  rw [he, hrefl, RingHom.id_comp]

/-- 两个图表的域范数经上述等价相容。 -/
theorem norm_eq_infinityChart (x : K) :
    infinityChartRingEquiv F K (Algebra.norm F⟮X⟯ (S := K) x) =
      Algebra.norm ↥(infinityChartField F K) (S := K) x :=
  Algebra.norm_eq_of_ringEquiv (infinityChartRingEquiv F K)
    (infinityChartRingEquiv_commutes F K) x

/-- 两个图表的域范数在 `K` 中的像一致。 -/
theorem algebraMap_norm_eq_infinityChart (x : K) :
    algebraMap F⟮X⟯ K (Algebra.norm F⟮X⟯ (S := K) x) =
      algebraMap ↥(infinityChartField F K) K
        (Algebra.norm ↥(infinityChartField F K) (S := K) x) := by
  rw [← norm_eq_infinityChart F K x]
  exact (DFunLike.congr_fun (infinityChartRingEquiv_commutes F K)
    (Algebra.norm F⟮X⟯ (S := K) x)).symm

/-! ## 整元素的范数就是域范数 -/

/-- 有限图 `F[X]` 上整元素的范数在标准图表域中的像等于域范数。 -/
theorem algebraMap_intNorm_eq_norm (r : ringOfIntegers F K) :
    algebraMap F[X] F⟮X⟯
        (Algebra.intNorm (Polynomial F) (ringOfIntegers F K) r) =
      Algebra.norm F⟮X⟯ (S := K) (algebraMap (ringOfIntegers F K) K r) :=
  Algebra.algebraMap_intNorm (L := K) r

/-- 倒数图 `F[y]` 上整元素的范数在 `K` 中的像等于标准图表的域范数。 -/
theorem algebraMap_intNorm_y_eq_norm (s : InfinityIntegers F K) :
    algebraMap ↥(infinityPolynomials F K) K
        (Algebra.intNorm ↥(infinityPolynomials F K) (InfinityIntegers F K) s) =
      algebraMap F⟮X⟯ K
        (@Algebra.norm F⟮X⟯ K _ _ (inferInstance : Algebra F⟮X⟯ K)
          (algebraMap (InfinityIntegers F K) K s)) := by
  have hmid : algebraMap ↥(infinityPolynomials F K) K
      (Algebra.intNorm ↥(infinityPolynomials F K) (InfinityIntegers F K) s) =
      algebraMap ↥(infinityChartField F K) K
        (@Algebra.norm ↥(infinityChartField F K) K _ _
          (inferInstance : Algebra ↥(infinityChartField F K) K)
          (algebraMap (InfinityIntegers F K) K s)) := by
    have hloc : IsLocalization (Algebra.algebraMapSubmonoid (InfinityIntegers F K)
        (nonZeroDivisors ↥(infinityPolynomials F K))) K :=
      @IsIntegralClosure.isLocalization ↥(infinityPolynomials F K) ↥(infinityChartField F K)
        _ _ _ _ K _ (InfinityIntegers F K) _ _ _ (infinityChart_tower F K) _ _ _ _ _ _
    haveI := hloc
    have hfree : Module.Free ↥(infinityPolynomials F K) (InfinityIntegers F K) :=
      @IsIntegralClosure.module_free ↥(infinityPolynomials F K) ↥(infinityChartField F K)
        _ _ _ _ K _ (InfinityIntegers F K) _ _ _ (infinityChart_tower F K) _ _ _ _ _ _ _
        (infinityChart_torsionFree F K) _
    haveI := hfree
    have hfin : Module.Finite ↥(infinityPolynomials F K) (InfinityIntegers F K) :=
      @IsIntegralClosure.finite ↥(infinityPolynomials F K) ↥(infinityChartField F K)
        _ _ _ _ K _ (InfinityIntegers F K) _ _ _ (infinityChart_tower F K) _ _ _ _ _ _ _ _ _
    haveI := hfin
    have h := @Algebra.norm_localization ↥(infinityPolynomials F K) (InfinityIntegers F K)
      _ _ _ ↥(infinityChartField F K) K _ _ _ _
      (nonZeroDivisors ↥(infinityPolynomials F K)) _ _ _ _ (infinityChart_tower F K) _ _ _ s
    rw [h]
    have hfun : ((Algebra.intNorm ↥(infinityPolynomials F K) (InfinityIntegers F K) :
        InfinityIntegers F K →* ↥(infinityPolynomials F K)) :
        InfinityIntegers F K → ↥(infinityPolynomials F K)) =
        (@Algebra.norm ↥(infinityPolynomials F K) (InfinityIntegers F K) _ _ _
          : InfinityIntegers F K → ↥(infinityPolynomials F K)) :=
      congrArg (fun f : InfinityIntegers F K →* ↥(infinityPolynomials F K) =>
        (f : InfinityIntegers F K → ↥(infinityPolynomials F K)))
        (Algebra.intNorm_eq_norm ↥(infinityPolynomials F K) (InfinityIntegers F K))
    rw [hfun]
    exact @IsScalarTower.algebraMap_apply ↥(infinityPolynomials F K)
      ↥(infinityChartField F K) K _ _ _ _ _ _
      (infinityChart_tower F K) _
  rw [hmid, ← algebraMap_norm_eq_infinityChart]

/-! ## 图表间的范数乘法关系 -/

/-- 有限图范数在 `K` 中的像就是标准图表的域范数。 -/
theorem algebraMap_intNorm_x_eq_norm (r : ringOfIntegers F K) :
    algebraMap F[X] K (Algebra.intNorm (Polynomial F) (ringOfIntegers F K) r) =
      algebraMap F⟮X⟯ K
        (@Algebra.norm F⟮X⟯ K _ _ (inferInstance : Algebra F⟮X⟯ K)
          (algebraMap (ringOfIntegers F K) K r)) := by
  rw [IsScalarTower.algebraMap_apply F[X] F⟮X⟯ K, algebraMap_intNorm_eq_norm]

/-- 图表间的范数乘法相容：若 `a = r * b`（在 `K` 中），则
`N_y a = N_x r * N_y b`（在 `K` 中）。 -/
theorem algebraMap_intNorm_y_eq_mul (r : ringOfIntegers F K)
    (a b : InfinityIntegers F K)
    (h : algebraMap (InfinityIntegers F K) K a =
      algebraMap (ringOfIntegers F K) K r * algebraMap (InfinityIntegers F K) K b) :
    algebraMap ↥(infinityPolynomials F K) K
        (Algebra.intNorm ↥(infinityPolynomials F K) (InfinityIntegers F K) a) =
      algebraMap F[X] K (Algebra.intNorm (Polynomial F) (ringOfIntegers F K) r) *
        algebraMap ↥(infinityPolynomials F K) K
          (Algebra.intNorm ↥(infinityPolynomials F K) (InfinityIntegers F K) b) := by
  have ha := algebraMap_intNorm_y_eq_norm F K a
  have hb := algebraMap_intNorm_y_eq_norm F K b
  have hr := algebraMap_intNorm_x_eq_norm F K r
  rw [ha, hb, hr, h]
  rw [MonoidHom.map_mul (@Algebra.norm F⟮X⟯ K _ _ (inferInstance : Algebra F⟮X⟯ K))]
  exact map_mul (algebraMap F⟮X⟯ K) _ _

/-! ## 下降公式

`N ∈ F[X]` 的反转多项式（在 `y` 图表中）满足
`y ^ natDegree N * N = Ninf`，且 `Ninf` 在 `y = 0` 处不为零。 -/

/-- `N ∈ F[X]` 的反转多项式，作为 `F[y]` 的元素。 -/
noncomputable def reverseInY (N : Polynomial F) : ↥(infinityPolynomials F K) :=
  infinityPolynomialsAlgEquiv F K N.reverse

/-- `eval₂` 与标准图表的代数映射一致。 -/
theorem eval₂_functionFieldX (p : Polynomial F) :
    Polynomial.eval₂ (algebraMap F K) (functionFieldX F K) p = algebraMap F[X] K p := by
  rw [← Polynomial.aeval_def]
  have h := Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom F F⟮X⟯ K)
    (RatFunc.X : F⟮X⟯) p
  rw [show (IsScalarTower.toAlgHom F F⟮X⟯ K) (RatFunc.X : F⟮X⟯) = functionFieldX F K from rfl]
    at h
  rw [h, aeval_RatFunc_X]
  exact (IsScalarTower.algebraMap_apply F[X] F⟮X⟯ K p).symm

/-- 沿标量塔的 `eval₂` 相容：先送入中间环再求值等于直接求值。 -/
theorem eval₂_algebraMap_algebraMap {R S T : Type*} [CommSemiring R] [CommSemiring S]
    [CommSemiring T] [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    (x : S) (p : Polynomial R) :
    Polynomial.eval₂ (algebraMap R T) (algebraMap S T x) p =
      algebraMap S T (Polynomial.eval₂ (algebraMap R S) x p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [Polynomial.eval₂_add, Polynomial.eval₂_add, map_add, hp, hq]
  | monomial n a =>
      simp only [Polynomial.eval₂_monomial]
      rw [IsScalarTower.algebraMap_apply R S T, ← map_pow, ← map_mul]

/-- `eval₂` 与倒数图表的代数映射一致。 -/
theorem eval₂_infinityCoord (p : Polynomial F) :
    Polynomial.eval₂ (algebraMap F K) (infinityCoord F K) p =
      algebraMap ↥(infinityPolynomials F K) K (infinityPolynomialsAlgEquiv F K p) := by
  have hcoord : infinityCoord F K =
      algebraMap ↥(infinityPolynomials F K) K (infinityChartX F K) := by
    rw [infinityCoord, IsScalarTower.algebraMap_apply ↥(infinityPolynomials F K)
      (InfinityIntegers F K) K]
  rw [hcoord]
  haveI htowF : IsScalarTower F ↥(infinityPolynomials F K) K :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  rw [eval₂_algebraMap_algebraMap (S := ↥(infinityPolynomials F K)) (T := K)
    (x := infinityChartX F K) p]
  congr 1
  rw [infinityPolynomialsAlgEquiv, Polynomial.algEquivOfTranscendental_apply, Polynomial.aeval_def]
  congr 2
  rw [infinityChartX, infinityPolynomialsAlgEquiv, Polynomial.algEquivOfTranscendental_apply,
    Polynomial.aeval_X]

/-- 下降公式：`y ^ natDegree N * N` 是 `F[y]` 中元素 `Ninf` 的像。 -/
theorem algebraMap_reverseInY (N : Polynomial F) :
    algebraMap ↥(infinityPolynomials F K) K (reverseInY F K N) =
      (infinityCoord F K) ^ N.natDegree * algebraMap F[X] K N := by
  haveI hInv : Invertible (functionFieldX F K) :=
    invertibleOfNonzero (functionFieldX_ne_zero F K)
  have h := Polynomial.eval₂_reflect_mul_pow (algebraMap F K) (functionFieldX F K)
    N.natDegree N le_rfl
  change Polynomial.eval₂ (algebraMap F K) (⅟(functionFieldX F K)) N.reverse *
      (functionFieldX F K) ^ N.natDegree =
    Polynomial.eval₂ (algebraMap F K) (functionFieldX F K) N at h
  have hinv : (⅟(functionFieldX F K)) = infinityCoord F K := by
    rw [invOf_eq_inv, infinityCoord_eq]
    rfl
  rw [hinv, eval₂_functionFieldX] at h
  have halg : Polynomial.eval₂ (algebraMap F K) (infinityCoord F K) N.reverse =
      algebraMap ↥(infinityPolynomials F K) K (reverseInY F K N) :=
    eval₂_infinityCoord F K N.reverse
  rw [halg] at h
  set n := N.natDegree with hn
  have hy : infinityCoord F K * functionFieldX F K = 1 := by
    rw [infinityCoord_eq, functionFieldXInv, inv_mul_cancel₀ (functionFieldX_ne_zero F K)]
  have hmul := congrArg (fun z => (infinityCoord F K) ^ n * z) h
  rw [← mul_assoc, mul_comm ((infinityCoord F K) ^ n) _, mul_assoc, ← mul_pow, hy, one_pow,
    mul_one] at hmul
  exact hmul

/-- 反转多项式非零。 -/
theorem reverseInY_ne_zero {N : Polynomial F} (hN : N ≠ 0) : reverseInY F K N ≠ 0 := by
  intro h
  apply hN
  have h2 : (infinityPolynomialsAlgEquiv F K).symm (reverseInY F K N) = 0 := by rw [h, map_zero]
  rw [show (infinityPolynomialsAlgEquiv F K).symm (reverseInY F K N) = N.reverse from
    AlgEquiv.symm_apply_apply _ _] at h2
  exact Polynomial.reverse_eq_zero.mp h2

/-- 反转多项式在 `y = 0` 处取值非零：其常数项是 `N` 的首项系数。 -/
theorem eval_zero_reverseInY {N : Polynomial F} (hN : N ≠ 0) :
    (infinityPolynomialsAlgEquiv F K).symm (reverseInY F K N) ≠ 0 := by
  have hcoeff : ((infinityPolynomialsAlgEquiv F K).symm (reverseInY F K N)).coeff 0 ≠ 0 := by
    rw [show (infinityPolynomialsAlgEquiv F K).symm (reverseInY F K N) = N.reverse from
      AlgEquiv.symm_apply_apply _ _, Polynomial.coeff_zero_reverse]
    exact Polynomial.leadingCoeff_ne_zero.mpr hN
  intro h
  exact hcoeff (by rw [h, Polynomial.coeff_zero])

/-- 反转多项式的 `degY` 等于 `natDegree` 减去 `(X)` 阶。 -/
theorem degY_reverseInY (N : Polynomial F) :
    degY F K (reverseInY F K N) = N.natDegree - N.natTrailingDegree := by
  unfold degY
  rw [show (infinityPolynomialsAlgEquiv F K).symm (reverseInY F K N) = N.reverse from
    AlgEquiv.symm_apply_apply _ _]
  exact Polynomial.reverse_natDegree N

/-! ## 无穷远部分

真正的无穷远部分只取 `(y)` 之上的位置（即 `X = ∞` 处的位置）。
两个图表的次数之和把中间位置数了两遍，这里用指示函数把它修正。 -/

/-- `x` 的无穷远部分：只保留 `(y)` 之上的位置。 -/
noncomputable def infinityPartFinsupp (x : K) : InfinityPlace F K →₀ ℤ := by
  classical
  exact
    Finsupp.onFinset (infinityPrincipalDivisorFinsupp F K x).support
      (fun P => if P.asIdeal ∈
          (Ideal.span {infinityChartX F K}).primesOver (InfinityIntegers F K)
        then infinityPrincipalDivisor F K x P else 0)
      (by
        intro P hP
        by_contra hmem
        apply hP
        split_ifs with h
        · simpa [Finsupp.mem_support_iff] using hmem
        · rfl)

@[simp]
theorem infinityPartFinsupp_apply (x : K) (P : InfinityPlace F K) :
    infinityPartFinsupp F K x P =
      if P.asIdeal ∈ (Ideal.span {infinityChartX F K}).primesOver (InfinityIntegers F K)
      then infinityPrincipalDivisor F K x P else 0 := by
  classical
  exact Finsupp.onFinset_apply

/-- 无穷远部分对乘法可加。 -/
theorem infinityPartFinsupp_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    infinityPartFinsupp F K (x * y) =
      infinityPartFinsupp F K x + infinityPartFinsupp F K y := by
  apply Finsupp.ext
  intro P
  rw [infinityPartFinsupp_apply, Finsupp.add_apply, infinityPartFinsupp_apply,
    infinityPartFinsupp_apply,
    show infinityPrincipalDivisor F K (x * y) P =
        infinityPrincipalDivisor F K x P + infinityPrincipalDivisor F K y P from
      congrFun (infinityPrincipalDivisor_mul F K hx hy) P]
  split_ifs <;> ring

/-- 无穷远部分的次数：各位置的阶乘以剩余次数之和。 -/
noncomputable def infinityPartDegree (x : K) : ℤ :=
  (infinityPartFinsupp F K x).sum fun P n => n * (infinityDegree F K P : ℤ)

/-- 单位元素的无穷远部分为零。 -/
theorem infinityPartFinsupp_one : infinityPartFinsupp F K (1 : K) = 0 := by
  apply Finsupp.ext
  intro P
  rw [infinityPartFinsupp_apply, Finsupp.zero_apply]
  split_ifs with h
  · simp
  · rfl

@[simp]
theorem infinityPartDegree_one : infinityPartDegree F K (1 : K) = 0 := by
  rw [infinityPartDegree, infinityPartFinsupp_one]
  simp

/-- 无穷远部分次数对乘法可加。 -/
theorem infinityPartDegree_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    infinityPartDegree F K (x * y) =
      infinityPartDegree F K x + infinityPartDegree F K y := by
  rw [infinityPartDegree, infinityPartFinsupp_mul F K hx hy]
  simp only [infinityPartDegree]
  rw [Finsupp.sum_add_index']
  · intro P; simp
  · intro P a b; ring

/-- 无穷远部分次数对逆取负。 -/
theorem infinityPartDegree_inv {x : K} (hx : x ≠ 0) :
    infinityPartDegree F K x⁻¹ = -infinityPartDegree F K x := by
  have h := infinityPartDegree_mul F K hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, infinityPartDegree_one] at h
  linarith

end

end FormalDerivative
