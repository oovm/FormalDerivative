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
在两个图表中各被数一次，它并不等于主除子的总次数；真正的无穷远部分只取 `(y)` 之上的位置，
即本文件的 `infinityPartDegree`。最终结果是 `productFormula`：
`principalDivisorDegree x + infinityPartDegree x = 0`（`x ≠ 0`）。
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

/-! ## `(y)` 处的纤维公式

`(y)` 是 `F[y]` 的极大理想。对 `s ∈ O_∞`，范数 `N_y s` 在 `(y)` 处的重数
等于 `(y)` 之上各位置的阶乘以惯性次数之和。 -/

/-- `(y)` 是 `F[y]` 的极大理想。 -/
theorem span_infinityChartX_isMaximal :
    (Ideal.span {infinityChartX F K}).IsMaximal := by
  haveI : (Ideal.span {(Polynomial.X : Polynomial F)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X
  have hmap : Ideal.map (infinityPolynomialsAlgEquiv F K).toRingHom
      (Ideal.span {(Polynomial.X : Polynomial F)}) =
        Ideal.span {infinityChartX F K} := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  rw [← hmap]
  exact Ideal.map_isMaximal_of_equiv (infinityPolynomialsAlgEquiv F K)

/-- `(y)` 作为 `F[y]` 的高度一素理想。 -/
noncomputable abbrev infinityChartSpectrum :
    IsDedekindDomain.HeightOneSpectrum ↥(infinityPolynomials F K) :=
  ⟨Ideal.span {infinityChartX F K}, (span_infinityChartX_isMaximal F K).isPrime, by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact infinityChartX_ne_zero F K⟩

/-- `(y)` 处范数重数等于上方各位置的阶乘惯性次数之和。 -/
theorem count_intNorm_y_eq_sum_fiber (s : InfinityIntegers F K) (hs : s ≠ 0)
    (t : Finset (InfinityPlace F K))
    (ht : ∀ q, multiplicity q.asIdeal (Ideal.span {s}) ≠ 0 → q ∈ t) :
    FractionalIdeal.count (FractionRing ↥(infinityPolynomials F K))
        (infinityChartSpectrum F K)
        (Ideal.span {Algebra.intNorm ↥(infinityPolynomials F K) (InfinityIntegers F K) s} :
          FractionalIdeal (nonZeroDivisors ↥(infinityPolynomials F K))
            (FractionRing ↥(infinityPolynomials F K))) =
      ∑ q ∈ t, ((multiplicity q.asIdeal (Ideal.span {s}) *
          q.asIdeal.inertiaDeg ↥(infinityPolynomials F K) : ℕ) : ℤ) *
        (if q.asIdeal.under ↥(infinityPolynomials F K) = Ideal.span {infinityChartX F K}
          then 1 else 0) := by
  classical
  set g : InfinityPlace F K → ↥(infinityPolynomials F K) :=
    fun q => generator (q.asIdeal.under ↥(infinityPolynomials F K)) with hg
  set n : InfinityPlace F K → ℕ :=
    fun q => multiplicity q.asIdeal (Ideal.span {s}) *
      q.asIdeal.inertiaDeg ↥(infinityPolynomials F K) with hn
  have hfac : Ideal.span {Algebra.intNorm ↥(infinityPolynomials F K) (InfinityIntegers F K) s} =
      ∏ q ∈ t, (Ideal.span {(g q : ↥(infinityPolynomials F K))}) ^ n q :=
    span_intNorm_eq_prod_y F K s hs t ht
  have hcoe : (Ideal.span {Algebra.intNorm ↥(infinityPolynomials F K) (InfinityIntegers F K) s} :
        FractionalIdeal (nonZeroDivisors ↥(infinityPolynomials F K))
          (FractionRing ↥(infinityPolynomials F K))) =
      ∏ q ∈ t, (((Ideal.span {(g q : ↥(infinityPolynomials F K))}) ^ n q : Ideal ↥(infinityPolynomials F K)) :
        FractionalIdeal (nonZeroDivisors ↥(infinityPolynomials F K))
          (FractionRing ↥(infinityPolynomials F K))) := by
    calc (Ideal.span {Algebra.intNorm ↥(infinityPolynomials F K) (InfinityIntegers F K) s} :
          FractionalIdeal (nonZeroDivisors ↥(infinityPolynomials F K))
            (FractionRing ↥(infinityPolynomials F K)))
        = ((∏ q ∈ t, (Ideal.span {(g q : ↥(infinityPolynomials F K))}) ^ n q :
            Ideal ↥(infinityPolynomials F K)) :
            FractionalIdeal (nonZeroDivisors ↥(infinityPolynomials F K))
              (FractionRing ↥(infinityPolynomials F K))) := by
          rw [hfac]
      _ = ∏ q ∈ t,
            (((Ideal.span {(g q : ↥(infinityPolynomials F K))}) ^ n q :
              Ideal ↥(infinityPolynomials F K)) :
              FractionalIdeal (nonZeroDivisors ↥(infinityPolynomials F K))
                (FractionRing ↥(infinityPolynomials F K))) := by
          simpa only [FractionalIdeal.coeIdealHom_apply] using
            (map_prod (FractionalIdeal.coeIdealHom (nonZeroDivisors ↥(infinityPolynomials F K))
              (FractionRing ↥(infinityPolynomials F K)))
              (fun q => ((Ideal.span {(g q : ↥(infinityPolynomials F K))}) ^ n q :
                Ideal ↥(infinityPolynomials F K))) t)
  rw [hcoe, FractionalIdeal.count_prod]
  · refine Finset.sum_congr rfl ?_
    intro q hq
    rw [FractionalIdeal.coeIdeal_pow, FractionalIdeal.count_pow, hn]
    have hq0 : Ideal.span {(g q : ↥(infinityPolynomials F K))} ≠ ⊥ := by
      rw [hg, Ideal.span_singleton_generator]
      exact Ideal.under_ne_bot (A := ↥(infinityPolynomials F K)) (P := q.asIdeal) q.ne_bot
    have hqprime : (Ideal.span {(g q : ↥(infinityPolynomials F K))}).IsPrime := by
      rw [hg, Ideal.span_singleton_generator]
      exact (inferInstance : (q.asIdeal.under ↥(infinityPolynomials F K)).IsMaximal).isPrime
    let vq : IsDedekindDomain.HeightOneSpectrum ↥(infinityPolynomials F K) :=
      ⟨Ideal.span {(g q : ↥(infinityPolynomials F K))}, hqprime, hq0⟩
    have hcount : FractionalIdeal.count (FractionRing ↥(infinityPolynomials F K))
        (infinityChartSpectrum F K)
        ((Ideal.span {(g q : ↥(infinityPolynomials F K))}) :
          FractionalIdeal (nonZeroDivisors ↥(infinityPolynomials F K))
            (FractionRing ↥(infinityPolynomials F K))) =
        if vq = infinityChartSpectrum F K then 1 else 0 :=
      FractionalIdeal.count_maximal (FractionRing ↥(infinityPolynomials F K))
        (infinityChartSpectrum F K) vq
    rw [hcount]
    have hvq_iff : vq = infinityChartSpectrum F K ↔
        q.asIdeal.under ↥(infinityPolynomials F K) = Ideal.span {infinityChartX F K} := by
      rw [IsDedekindDomain.HeightOneSpectrum.ext_iff]
      show Ideal.span {(g q : ↥(infinityPolynomials F K))} = Ideal.span {infinityChartX F K} ↔
        q.asIdeal.under ↥(infinityPolynomials F K) = Ideal.span {infinityChartX F K}
      rw [hg, Ideal.span_singleton_generator]
    rw [hvq_iff]
    rfl
  · intro q hq
    exact FractionalIdeal.coeIdeal_ne_zero.mpr (pow_ne_zero _ (by
      rw [hg, Ideal.span_singleton_generator]
      exact Ideal.under_ne_bot (A := ↥(infinityPolynomials F K)) (P := q.asIdeal) q.ne_bot))

/-- 整元素的无穷远部分次数等于其范数在 `(y)` 处的重数。 -/
theorem infinityPartDegree_algebraMap_eq_count (s : InfinityIntegers F K) (hs : s ≠ 0)
    (t : Finset (InfinityPlace F K))
    (ht : ∀ q, multiplicity q.asIdeal (Ideal.span {s}) ≠ 0 → q ∈ t) :
    infinityPartDegree F K (algebraMap (InfinityIntegers F K) K s) =
      FractionalIdeal.count (FractionRing ↥(infinityPolynomials F K))
        (infinityChartSpectrum F K)
        (Ideal.span {Algebra.intNorm ↥(infinityPolynomials F K) (InfinityIntegers F K) s} :
          FractionalIdeal (nonZeroDivisors ↥(infinityPolynomials F K))
            (FractionRing ↥(infinityPolynomials F K))) := by
  classical
  rw [count_intNorm_y_eq_sum_fiber F K s hs t ht, infinityPartDegree]
  refine Eq.trans (Finsupp.sum_of_support_subset
    (infinityPartFinsupp F K (algebraMap (InfinityIntegers F K) K s)) (s := t)
    ?_ (fun P n => n * (infinityDegree F K P : ℤ)) (by intro i _; simp)) ?_
  · intro P hPne
    by_contra hPt
    have hzero : infinityPartFinsupp F K (algebraMap (InfinityIntegers F K) K s) P = 0 := by
      rw [infinityPartFinsupp_apply]
      split_ifs with hmem
      · have hm0 : multiplicity P.asIdeal (Ideal.span {s}) = 0 := by
          by_contra hne
          exact hPt (ht P hne)
        rw [infinityPrincipalDivisor_algebraMap_eq_infinityOrder F K P hs,
          infinityOrder_algebraMap_eq_multiplicity F K P hs, hm0]
        norm_num
      · rfl
    exact (Finsupp.mem_support_iff.mp hPne) hzero
  · refine Finset.sum_congr rfl ?_
    intro P hP
    rw [infinityPartFinsupp_apply]
    by_cases hmem : P.asIdeal ∈
        (Ideal.span {infinityChartX F K}).primesOver (InfinityIntegers F K)
    · rw [if_pos hmem,
        infinityPrincipalDivisor_algebraMap_eq_infinityOrder F K P hs,
        infinityOrder_algebraMap_eq_multiplicity F K P hs,
        infinityDegree_eq_inertiaDeg F K P hmem,
        if_pos (show Ideal.under (↥(infinityPolynomials F K)) P.asIdeal =
            Ideal.span {infinityChartX F K} from
          ((Ideal.liesOver_iff P.asIdeal (Ideal.span {infinityChartX F K})).mp hmem.2).symm)]
      push_cast
      ring
    · rw [if_neg hmem]
      have hne : Ideal.under (↥(infinityPolynomials F K)) P.asIdeal ≠
          Ideal.span {infinityChartX F K} := by
        intro h
        exact hmem ⟨P.isPrime,
          (Ideal.liesOver_iff P.asIdeal (Ideal.span {infinityChartX F K})).mpr h.symm⟩
      rw [if_neg hne]
      ring

/-! ## 反转多项式在 `(y)` 处不为零 -/

/-- `(y)` 不整除反转多项式的主理想。 -/
theorem not_dvd_span_reverseInY {N : Polynomial F} (hN : N ≠ 0) :
    ¬ (Ideal.span {infinityChartX F K}) ∣ Ideal.span {reverseInY F K N} := by
  intro h
  have hcoeff : ((infinityPolynomialsAlgEquiv F K).symm (reverseInY F K N)).coeff 0 ≠ 0 := by
    rw [show (infinityPolynomialsAlgEquiv F K).symm (reverseInY F K N) = N.reverse from
      AlgEquiv.symm_apply_apply _ _, Polynomial.coeff_zero_reverse]
    exact Polynomial.leadingCoeff_ne_zero.mpr hN
  have hmem : reverseInY F K N ∈ Ideal.span {infinityChartX F K} :=
    (Ideal.dvd_iff_le.mp h) (Ideal.mem_span_singleton_self _)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
  have hc' : (infinityPolynomialsAlgEquiv F K).symm (reverseInY F K N) =
      Polynomial.X * (infinityPolynomialsAlgEquiv F K).symm c := by
    rw [hc, map_mul]
    congr 1
    rw [infinityChartX]
    exact AlgEquiv.symm_apply_apply _ _
  rw [hc'] at hcoeff
  have hdvd : Polynomial.X ∣ Polynomial.X * (infinityPolynomialsAlgEquiv F K).symm c :=
    dvd_mul_right _ _
  exact hcoeff (Polynomial.X_dvd_iff.mp hdvd)

/-- 主理想在 `(y)` 处的重数为零当且仅当 `(y)` 不整除它。 -/
theorem count_span_eq_zero_of_not_dvd {P : ↥(infinityPolynomials F K)} (hP : P ≠ 0)
    (h : ¬ (Ideal.span {infinityChartX F K}) ∣ Ideal.span {P}) :
    FractionalIdeal.count (FractionRing ↥(infinityPolynomials F K))
      (infinityChartSpectrum F K)
      (Ideal.span {P} : FractionalIdeal (nonZeroDivisors ↥(infinityPolynomials F K))
        (FractionRing ↥(infinityPolynomials F K))) = 0 := by
  classical
  have hJ : Ideal.span {P} ≠ ⊥ := by
    simpa [Ideal.span_singleton_eq_bot] using hP
  have hpne : Ideal.span {infinityChartX F K} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact infinityChartX_ne_zero F K
  let p0 : Ideal ↥(infinityPolynomials F K) := Ideal.span {infinityChartX F K}
  let v0 : IsDedekindDomain.HeightOneSpectrum ↥(infinityPolynomials F K) :=
    ⟨p0, (span_infinityChartX_isMaximal F K).isPrime, hpne⟩
  have hv0 : infinityChartSpectrum F K = v0 := rfl
  rw [hv0]
  rw [FractionalIdeal.count_coeIdeal _ _ hJ, Ideal.count_associates_factors_eq hJ v0.isPrime
    v0.ne_bot, Nat.cast_eq_zero]
  have hfm : FiniteMultiplicity p0 (Ideal.span {P}) :=
    FiniteMultiplicity.of_prime_left v0.prime hJ
  have h0 : multiplicity p0 (Ideal.span {P}) = 0 :=
    multiplicity_eq_zero_of_not_dvd h
  have hmain : (↑(Multiset.count p0
      (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {P}))) : ℕ∞) =
      ↑(multiplicity p0 (Ideal.span {P})) := by
    rw [show (↑(Multiset.count p0
        (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {P}))) : ℕ∞) =
        (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {P})).count
          (normalize p0) by rw [normalize_eq]]
    rw [← UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors v0.irreducible hJ]
    exact FiniteMultiplicity.emultiplicity_eq_multiplicity hfm
  have hzero : (↑(Multiset.count p0
      (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {P}))) : ℕ∞) =
      (↑(0 : ℕ) : ℕ∞) := by
    rw [hmain, h0]
  exact_mod_cast hzero

/-- 整元素的无穷远部分次数等于其范数在 `(y)` 处的重数（自动选取支撑）。 -/
theorem infinityPartDegree_algebraMap_eq_count' (s : InfinityIntegers F K) (hs : s ≠ 0) :
    infinityPartDegree F K (algebraMap (InfinityIntegers F K) K s) =
      FractionalIdeal.count (FractionRing ↥(infinityPolynomials F K))
        (infinityChartSpectrum F K)
        (Ideal.span {Algebra.intNorm ↥(infinityPolynomials F K) (InfinityIntegers F K) s} :
          FractionalIdeal (nonZeroDivisors ↥(infinityPolynomials F K))
            (FractionRing ↥(infinityPolynomials F K))) := by
  have hI : Ideal.span {s} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hfin := Ideal.hasFiniteMulSupport (R := InfinityIntegers F K) hI
  have hfin' : (Function.mulSupport fun v : InfinityPlace F K =>
      v.maxPowDividing (Ideal.span {s})).Finite := hfin
  refine infinityPartDegree_algebraMap_eq_count F K s hs hfin'.toFinset ?_
  intro q hq
  rw [Set.Finite.mem_toFinset, Function.mem_mulSupport]
  rw [IsDedekindDomain.HeightOneSpectrum.maxPowDividing_eq_pow_multiplicity hI, Ideal.one_eq_top]
  intro htop
  rcases Ideal.pow_eq_top_iff.mp htop with h | h
  · exact q.isMaximal.ne_top h
  · exact hq h

/-! ## 主除子的无穷远部分 -/

/-- 主除子在无穷远处的次数等于负的范数次数。 -/
theorem infinityPartDegree_eq_neg_natDegree (r : ringOfIntegers F K) (hr : r ≠ 0) :
    infinityPartDegree F K (algebraMap (ringOfIntegers F K) K r) =
      -((Algebra.intNorm (Polynomial F) (ringOfIntegers F K) r).natDegree : ℤ) := by
  classical
  set N : Polynomial F := Algebra.intNorm (Polynomial F) (ringOfIntegers F K) r with hNdef
  have hN : N ≠ 0 := by rw [hNdef]; exact Algebra.intNorm_ne_zero.mpr hr
  obtain ⟨a, b, hb, hrab⟩ := IsFractionRing.div_surjective (InfinityIntegers F K)
    (algebraMap (ringOfIntegers F K) K r)
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbK : (algebraMap (InfinityIntegers F K) K b) ≠ 0 :=
    (IsFractionRing.injective (InfinityIntegers F K) K).ne hb0
  have haK : (algebraMap (InfinityIntegers F K) K a) ≠ 0 := by
    intro h
    have hzero : algebraMap (ringOfIntegers F K) K r = 0 := by
      rw [← hrab, h, zero_div]
    exact hr ((IsFractionRing.injective (ringOfIntegers F K) K) hzero)
  have hab : algebraMap (InfinityIntegers F K) K a =
      algebraMap (ringOfIntegers F K) K r * algebraMap (InfinityIntegers F K) K b := by
    rw [← hrab, div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hbK, mul_one]
  have ha : a ≠ 0 := by
    intro h
    exact haK (by rw [h, map_zero])
  set A : ↥(infinityPolynomials F K) :=
    Algebra.intNorm ↥(infinityPolynomials F K) (InfinityIntegers F K) a with hA
  set B : ↥(infinityPolynomials F K) :=
    Algebra.intNorm ↥(infinityPolynomials F K) (InfinityIntegers F K) b with hB
  have hA0 : A ≠ 0 := by rw [hA]; exact Algebra.intNorm_ne_zero.mpr ha
  have hB0 : B ≠ 0 := by rw [hB]; exact Algebra.intNorm_ne_zero.mpr hb0
  have hNinf : reverseInY F K N ≠ 0 := reverseInY_ne_zero F K hN
  have hnorm := algebraMap_intNorm_y_eq_mul F K r a b hab
  rw [← hA, ← hB, ← hNdef] at hnorm
  have hdesc := algebraMap_reverseInY F K N
  have hK : (infinityCoord F K) ^ N.natDegree * algebraMap ↥(infinityPolynomials F K) K A =
      algebraMap ↥(infinityPolynomials F K) K (reverseInY F K N) *
        algebraMap ↥(infinityPolynomials F K) K B := by
    rw [hnorm, ← mul_assoc, ← hdesc]
  have hinj : Function.Injective (algebraMap ↥(infinityPolynomials F K) K) := by
    intro x y hxy
    apply IsFractionRing.injective ↥(infinityPolynomials F K) ↥(infinityChartField F K)
    apply Subtype.ext
    change algebraMap ↥(infinityPolynomials F K) K x =
      algebraMap ↥(infinityPolynomials F K) K y
    exact hxy
  have hident : (infinityChartX F K) ^ N.natDegree * A = reverseInY F K N * B := by
    apply hinj
    rw [map_mul, map_pow, map_mul]
    rw [show algebraMap ↥(infinityPolynomials F K) K (infinityChartX F K) =
        infinityCoord F K from by
      rw [infinityCoord, ← IsScalarTower.algebraMap_apply ↥(infinityPolynomials F K)
        (InfinityIntegers F K) K]]
    exact hK
  have hspan : (Ideal.span {(infinityChartX F K) ^ N.natDegree * A} :
        FractionalIdeal (nonZeroDivisors ↥(infinityPolynomials F K))
          (FractionRing ↥(infinityPolynomials F K))) =
      (Ideal.span {reverseInY F K N * B} :
        FractionalIdeal (nonZeroDivisors ↥(infinityPolynomials F K))
          (FractionRing ↥(infinityPolynomials F K))) := by
    rw [hident]
  have hleft : (Ideal.span {(infinityChartX F K) ^ N.natDegree * A} :
        FractionalIdeal (nonZeroDivisors ↥(infinityPolynomials F K))
          (FractionRing ↥(infinityPolynomials F K))) =
      (Ideal.span {infinityChartX F K} :
          FractionalIdeal (nonZeroDivisors ↥(infinityPolynomials F K))
            (FractionRing ↥(infinityPolynomials F K))) ^ N.natDegree *
        (Ideal.span {A} :
          FractionalIdeal (nonZeroDivisors ↥(infinityPolynomials F K))
            (FractionRing ↥(infinityPolynomials F K))) := by
    rw [← FractionalIdeal.coeIdeal_pow, ← FractionalIdeal.coeIdeal_mul,
      Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton]
  have hright : (Ideal.span {reverseInY F K N * B} :
        FractionalIdeal (nonZeroDivisors ↥(infinityPolynomials F K))
          (FractionRing ↥(infinityPolynomials F K))) =
      (Ideal.span {reverseInY F K N} :
          FractionalIdeal (nonZeroDivisors ↥(infinityPolynomials F K))
            (FractionRing ↥(infinityPolynomials F K))) *
        (Ideal.span {B} :
          FractionalIdeal (nonZeroDivisors ↥(infinityPolynomials F K))
            (FractionRing ↥(infinityPolynomials F K))) := by
    rw [← FractionalIdeal.coeIdeal_mul, ← Ideal.span_singleton_mul_span_singleton]
  have hcountKey : FractionalIdeal.count (FractionRing ↥(infinityPolynomials F K))
        (infinityChartSpectrum F K)
        (Ideal.span {A} : FractionalIdeal (nonZeroDivisors ↥(infinityPolynomials F K))
          (FractionRing ↥(infinityPolynomials F K))) -
      FractionalIdeal.count (FractionRing ↥(infinityPolynomials F K))
        (infinityChartSpectrum F K)
        (Ideal.span {B} : FractionalIdeal (nonZeroDivisors ↥(infinityPolynomials F K))
          (FractionRing ↥(infinityPolynomials F K))) = -(N.natDegree : ℤ) := by
    have h1 := congrArg (fun J => FractionalIdeal.count
      (FractionRing ↥(infinityPolynomials F K)) (infinityChartSpectrum F K) J) hspan
    have hY0 : (Ideal.span {infinityChartX F K} :
        Ideal ↥(infinityPolynomials F K)) ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact infinityChartX_ne_zero F K
    have hA0' : (Ideal.span {A} : Ideal ↥(infinityPolynomials F K)) ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact hA0
    have hB0' : (Ideal.span {B} : Ideal ↥(infinityPolynomials F K)) ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact hB0
    have hNinf0 : (Ideal.span {reverseInY F K N} :
        Ideal ↥(infinityPolynomials F K)) ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact hNinf
    have hpow0 : ((Ideal.span {infinityChartX F K} :
        FractionalIdeal (nonZeroDivisors ↥(infinityPolynomials F K))
          (FractionRing ↥(infinityPolynomials F K))) ^ N.natDegree) ≠ 0 :=
      pow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr hY0)
    have hAFI : (Ideal.span {A} : FractionalIdeal (nonZeroDivisors ↥(infinityPolynomials F K))
        (FractionRing ↥(infinityPolynomials F K))) ≠ 0 :=
      FractionalIdeal.coeIdeal_ne_zero.mpr hA0'
    have hBFI : (Ideal.span {B} : FractionalIdeal (nonZeroDivisors ↥(infinityPolynomials F K))
        (FractionRing ↥(infinityPolynomials F K))) ≠ 0 :=
      FractionalIdeal.coeIdeal_ne_zero.mpr hB0'
    have hNinfFI : (Ideal.span {reverseInY F K N} :
        FractionalIdeal (nonZeroDivisors ↥(infinityPolynomials F K))
          (FractionRing ↥(infinityPolynomials F K))) ≠ 0 :=
      FractionalIdeal.coeIdeal_ne_zero.mpr hNinf0
    rw [hleft, hright] at h1
    rw [FractionalIdeal.count_mul (FractionRing ↥(infinityPolynomials F K))
        (infinityChartSpectrum F K) hpow0 hAFI,
      FractionalIdeal.count_mul (FractionRing ↥(infinityPolynomials F K))
        (infinityChartSpectrum F K) hNinfFI hBFI] at h1
    rw [FractionalIdeal.count_pow, FractionalIdeal.count_self, mul_one,
      count_span_eq_zero_of_not_dvd F K hNinf (not_dvd_span_reverseInY F K hN)] at h1
    linarith
  rw [← hrab, div_eq_mul_inv,
    infinityPartDegree_mul F K haK (inv_ne_zero hbK), infinityPartDegree_inv F K hbK,
    infinityPartDegree_algebraMap_eq_count' F K a ha,
    infinityPartDegree_algebraMap_eq_count' F K b hb0,
    show Algebra.intNorm ↥(infinityPolynomials F K) (InfinityIntegers F K) a = A from hA.symm,
    show Algebra.intNorm ↥(infinityPolynomials F K) (InfinityIntegers F K) b = B from hB.symm]
  linarith [hcountKey]

/-! ## 乘积公式 -/

/-- **函数域乘积公式**：非零元素的主除子总次数为零。

有限图 `F[X]` 部分给出 `natDegree (intNorm r)`，真正的无穷远部分给出其相反数；
对一般的 `x = r / s` 用乘性延拓。 -/
theorem productFormula {x : K} (hx : x ≠ 0) :
    principalDivisorDegree F K x + infinityPartDegree F K x = 0 := by
  classical
  obtain ⟨r, s, hs, hrs⟩ := IsFractionRing.div_surjective (ringOfIntegers F K) x
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  have hsK : (algebraMap (ringOfIntegers F K) K s) ≠ 0 :=
    (IsFractionRing.injective (ringOfIntegers F K) K).ne hs0
  have hrK : (algebraMap (ringOfIntegers F K) K r) ≠ 0 := by
    intro h
    exact hx (by rw [← hrs, h, zero_div])
  have hr : r ≠ 0 := by
    intro h
    exact hrK (by rw [h, map_zero])
  have h1 : principalDivisorDegree F K (algebraMap (ringOfIntegers F K) K r) +
      infinityPartDegree F K (algebraMap (ringOfIntegers F K) K r) = 0 := by
    rw [principalDivisorDegree_eq_natDegree_intNorm F K r hr,
      infinityPartDegree_eq_neg_natDegree F K r hr]
    ring
  have h2 : principalDivisorDegree F K (algebraMap (ringOfIntegers F K) K s) +
      infinityPartDegree F K (algebraMap (ringOfIntegers F K) K s) = 0 := by
    rw [principalDivisorDegree_eq_natDegree_intNorm F K s hs0,
      infinityPartDegree_eq_neg_natDegree F K s hs0]
    ring
  rw [← hrs, div_eq_mul_inv,
    principalDivisorDegree_mul F K hrK (inv_ne_zero hsK),
    infinityPartDegree_mul F K hrK (inv_ne_zero hsK),
    principalDivisorDegree_inv, infinityPartDegree_inv F K hsK]
  linarith

end

end FormalDerivative
