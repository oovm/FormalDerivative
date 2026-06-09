import FormalDerivative.Algebra.FunctionFieldTwoChartH1
import FormalDerivative.Algebra.FunctionFieldTwoChartEuler
import FormalDerivative.Algebra.FunctionFieldInfinityIdealQuotientDegree
import Mathlib.Algebra.Polynomial.Laurent

/-!
# 两图过渡矩阵的 Smith 指数：局部底环归一化

本文件逐步把 `twoChartH0`、`twoChartH1` 接到有限图整基的 Laurent 坐标。
局部 Smith 因子一律取底 DVR `F[Y]_(Y)` 的参数 `Y` 的指数；不在各点的
uniformizer 上计数，因而不混入剩余次数或分歧指数权重。

当前先证明与函数域无关的 Laurent 系数坐标引理。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors LaurentPolynomial
open Polynomial FunctionField Module Matrix

noncomputable section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 800000
set_option linter.unusedSectionVars false

namespace TwoChartSmith

/-- `X` 在 `RatFunc F` 中作为可逆元。 -/
noncomputable def ratFuncXUnit (F : Type*) [Field F] : (F⟮X⟯)ˣ :=
  Units.mk0 RatFunc.X RatFunc.X_ne_zero

/-- Laurent 多项式到有理函数域的自然映射，`T 1 ↦ X`。 -/
noncomputable def laurentToRatFunc (F : Type*) [Field F] : F[T;T⁻¹] →+* F⟮X⟯ :=
  LaurentPolynomial.eval₂ (algebraMap F F⟮X⟯) (ratFuncXUnit F)

@[simp]
theorem laurentToRatFunc_toLaurent (F : Type*) [Field F] (p : F[X]) :
    laurentToRatFunc F p.toLaurent = algebraMap F[X] F⟮X⟯ p := by
  unfold laurentToRatFunc
  rw [LaurentPolynomial.eval₂_toLaurent]
  exact aeval_RatFunc_X F p

@[simp]
theorem laurentToRatFunc_T (F : Type*) [Field F] (n : ℤ) :
    laurentToRatFunc F (LaurentPolynomial.T n) =
      (RatFunc.X ^ n : F⟮X⟯) := by
  unfold laurentToRatFunc
  rw [LaurentPolynomial.eval₂_T]
  simp [ratFuncXUnit, Units.val_zpow_eq_zpow_val]

/-- 自然映射到 `F(X)` 是单射。 -/
theorem laurentToRatFunc_injective (F : Type*) [Field F] :
    Function.Injective (laurentToRatFunc F) := by
  rw [injective_iff_map_eq_zero]
  intro l hl
  induction l using LaurentPolynomial.induction_on_mul_T with
  | _ p n =>
      rw [map_mul, laurentToRatFunc_toLaurent, laurentToRatFunc_T] at hl
      have hXne : (RatFunc.X ^ (-(n : ℤ)) : F⟮X⟯) ≠ 0 :=
        zpow_ne_zero _ RatFunc.X_ne_zero
      have hp : algebraMap F[X] F⟮X⟯ p = 0 := by
        apply (mul_eq_zero.mp hl).resolve_right hXne
      have hp0 : p = 0 := RatFunc.algebraMap_injective F (by simpa using hp)
      subst p
      simp

/-- 一个有理函数可由 Laurent 多项式表示，当且仅当某个 `X^n` 倍是多项式。 -/
theorem mem_range_laurentToRatFunc_iff (F : Type*) [Field F] (q : F⟮X⟯) :
    q ∈ Set.range (laurentToRatFunc F) ↔
      ∃ n : ℕ, ∃ p : F[X], q * RatFunc.X ^ n = algebraMap F[X] F⟮X⟯ p := by
  constructor
  · rintro ⟨l, rfl⟩
    induction l using LaurentPolynomial.induction_on_mul_T with
    | _ p n =>
        refine ⟨n, p, ?_⟩
        rw [map_mul, laurentToRatFunc_toLaurent, laurentToRatFunc_T]
        rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ RatFunc.X_ne_zero]
        simp
  · rintro ⟨n, p, hq⟩
    refine ⟨p.toLaurent * LaurentPolynomial.T (-(n : ℤ)), ?_⟩
    rw [map_mul, laurentToRatFunc_toLaurent, laurentToRatFunc_T]
    have hXne : (RatFunc.X ^ n : F⟮X⟯) ≠ 0 := pow_ne_zero n RatFunc.X_ne_zero
    calc
      algebraMap F[X] F⟮X⟯ p * RatFunc.X ^ (-(n : ℤ)) =
          (q * RatFunc.X ^ n) * RatFunc.X ^ (-(n : ℤ)) := by rw [hq]
      _ = q := by
        rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ RatFunc.X_ne_zero]
        simp

section Coordinates

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]
variable (ι : Type*) [Fintype ι] [DecidableEq ι]
  (b : Module.Basis ι F[X] (ringOfIntegers F K))

/-- 固定有限图整基后，`K` 的 `F(X)`-坐标。 -/
noncomputable def twoChartFieldBasis : Module.Basis ι F⟮X⟯ K :=
  basisBase F K ι b

/-- 坐标的逐分量 Laurent 求值。 -/
noncomputable def laurentCoordsToField (l : ι → F[T;T⁻¹]) : ι → F⟮X⟯ :=
  fun i => laurentToRatFunc F (l i)

/-- 把 `F(X)`-坐标重新组装成 `K` 中元素。 -/
noncomputable def ratFuncCoordsToK (c : ι → F⟮X⟯) : K :=
  (twoChartFieldBasis F K ι b).equivFun.symm c

theorem ratFuncCoordsToK_apply (c : ι → F⟮X⟯) :
    ratFuncCoordsToK F K ι b c =
      ∑ i, c i • (b i : K) := by
  exact (twoChartFieldBasis F K ι b).equivFun_symm_apply c

theorem fieldCoords_ratFuncCoordsToK (c : ι → F⟮X⟯) :
    (twoChartFieldBasis F K ι b).equivFun (ratFuncCoordsToK F K ι b c) = c := by
  exact (twoChartFieldBasis F K ι b).equivFun.apply_symm_apply c

/-- `K` 中元素的 `F(X)`-坐标展开。 -/
theorem ratFuncCoordsToK_fieldCoords (z : K) :
    ratFuncCoordsToK F K ι b ((twoChartFieldBasis F K ι b).equivFun z) = z := by
  exact (twoChartFieldBasis F K ι b).equivFun.symm_apply_apply z

/-- `X` 在 `K` 中的像与 `F(X)` 中标准 `X` 一致。 -/
theorem twoChart_map_pow_X (n : ℕ) :
    algebraMap F⟮X⟯ K (RatFunc.X ^ n) = functionFieldX F K ^ n := by
  rw [map_pow]
  congr 1
  exact (functionFieldX F K).symm

/-- 若所有坐标乘 `X^n` 都来自多项式，则 `X^n z ∈ B0`。 -/
theorem powX_mul_ratFuncCoordsToK_mem_B0
    (c : ι → F⟮X⟯) (n : ℕ) (p : ι → F[X])
    (hp : ∀ i, c i * RatFunc.X ^ n = algebraMap F[X] F⟮X⟯ (p i)) :
    functionFieldX F K ^ n * ratFuncCoordsToK F K ι b c ∈ twoChartB0 F K := by
  let y : ringOfIntegers F K := ∑ i, p i • b i
  have hyK : (y : K) = ratFuncCoordsToK F K ι b c * functionFieldX F K ^ n := by
    rw [ratFuncCoordsToK_apply]
    change algebraMap (ringOfIntegers F K) K (∑ i, p i • b i) =
      (∑ i, c i • (b i : K)) * functionFieldX F K ^ n
    rw [map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    change algebraMap (ringOfIntegers F K) K (p i • b i) =
      (c i • (b i : K)) * functionFieldX F K ^ n
    rw [Algebra.smul_def, map_mul,
      ← IsScalarTower.algebraMap_apply F[X] (ringOfIntegers F K) K]
    have hpi : algebraMap F[X] K (p i) =
        algebraMap F⟮X⟯ K (c i * RatFunc.X ^ n) := by
      rw [hp i, IsScalarTower.algebraMap_apply F[X] F⟮X⟯ K]
    rw [hpi, map_mul, twoChart_map_pow_X, Algebra.smul_def]
    ring
  have hcomm : ratFuncCoordsToK F K ι b c * functionFieldX F K ^ n =
      functionFieldX F K ^ n * ratFuncCoordsToK F K ι b c := mul_comm _ _
  rw [← hcomm, ← hyK]
  exact y.2

/-- `B01` 中元素的每个 `F(X)`-坐标都属于 Laurent 多项式环。 -/
theorem twoChartB01_coords_mem_range (z : K) (hz : z ∈ twoChartB01 F K) :
    ∀ i, (twoChartFieldBasis F K ι b).equivFun z i ∈
      Set.range (laurentToRatFunc F) := by
  obtain ⟨n, hn⟩ := (mem_twoChartB01_iff F K).mp hz
  let y : ringOfIntegers F K := ⟨functionFieldX F K ^ n * z, (mem_twoChartB0 F K).mp hn⟩
  let p : ι → F[X] := b.repr y
  have hsum : y = ∑ i, p i • b i := (b.sum_repr y).symm
  have hyK : (y : K) = ∑ i, algebraMap F[X] F⟮X⟯ (p i) • (b i : K) := by
    calc
      (y : K) = ((∑ i, p i • b i : ringOfIntegers F K) : K) := congrArg _ hsum
      _ = ∑ i, algebraMap F[X] F⟮X⟯ (p i) • (b i : K) :=
        coe_sum_expansion F K ι b p
  have hzK : functionFieldX F K ^ n * z =
      ∑ i, algebraMap F[X] F⟮X⟯ (p i) • (b i : K) := hyK
  have hcoords : (twoChartFieldBasis F K ι b).equivFun
      (functionFieldX F K ^ n * z) = fun i => algebraMap F[X] F⟮X⟯ (p i) := by
    rw [hzK]
    apply (twoChartFieldBasis F K ι b).repr_sum_self
  have hmul : (twoChartFieldBasis F K ι b).equivFun
      (functionFieldX F K ^ n * z) =
      fun i => (twoChartFieldBasis F K ι b).equivFun z i * RatFunc.X ^ n := by
    have hXn : functionFieldX F K ^ n = algebraMap F⟮X⟯ K (RatFunc.X ^ n) :=
      (twoChart_map_pow_X F K n).symm
    rw [hXn, ← map_smul]
    rfl
  intro i
  rw [mem_range_laurentToRatFunc_iff F]
  refine ⟨n, p i, ?_⟩
  exact congrFun (hcoords.symm.trans hmul) i

/-- 一组 Laurent 坐标所表示的 `K` 元素属于 `B01`。 -/
theorem laurentCoords_mem_twoChartB01 (l : ι → F[T;T⁻¹]) :
    ratFuncCoordsToK F K ι b (laurentCoordsToField F l) ∈ twoChartB01 F K := by
  choose n p hp using fun i => (mem_range_laurentToRatFunc_iff F (laurentToRatFunc F (l i))).mp
    ⟨l i, rfl⟩
  let N : ℕ := ∑ i, n i
  have hni : ∀ i, n i ≤ N := fun i => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  let pN : ι → F[X] := fun i => Polynomial.X ^ (N - n i) * p i
  have hpN : ∀ i, laurentToRatFunc F (l i) * RatFunc.X ^ N =
      algebraMap F[X] F⟮X⟯ (pN i) := by
    intro i
    rw [show N = (N - n i) + n i from (Nat.sub_add_cancel (hni i)).symm, pow_add,
      ← mul_assoc, hp i, ← IsScalarTower.algebraMap_apply F[X] F⟮X⟯ K]
    simp [pN, map_mul, twoChart_algebraMap_X]
  let c : ι → F⟮X⟯ := laurentCoordsToField F l
  have hB0 := powX_mul_ratFuncCoordsToK_mem_B0 F K ι b c N pN hpN
  exact ⟨N, hB0⟩

end Coordinates

end

end FormalDerivative
