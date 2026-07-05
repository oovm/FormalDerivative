import FormalDerivativeFermat.Comparison.FermatAbcHeight

/-!
# 费马高度界的直接推论

本文件收集 `FermatAbcHeight` 的代数推论：

* 极点高度非负；
* `F(t)` 上在 `D(u^n) ≠ 0` 时与 `n ≥ 3` 矛盾；
* 若另行给出坐标高度 `h(u,v)=n·e`，则得到
  `n(n-3)e ≤ 2g_a-2`。

最后一项的 `e` 目前是显式次数参数。把它等同于“到费马曲线的映射次数”，
以及把两图算术亏格等同于光滑射影曲线的几何亏格，仍需单独的几何桥接。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors
open Polynomial FunctionField

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

noncomputable section

/-- 三个主除子的逐点最小值不超过 `0`。 -/
theorem divisorMin_apply_le_zero (u v : K) (P : Place F K) :
    divisorMin F K (trueDivisorFinsupp F K u)
      (trueDivisorFinsupp F K v) (trueDivisorFinsupp F K 1) P ≤ 0 := by
  rw [divisorMin_apply]
  have hone : trueDivisorFinsupp F K (1 : K) P = 0 := by
    rw [trueDivisorFinsupp_one]
    rfl
  rw [hone]
  exact le_trans (min_le_right _ _) (min_le_right _ 0)

/-- 最小阶次数非正。 -/
theorem minOrderDegree_nonpos (u v : K) : minOrderDegree F K u v 1 ≤ 0 := by
  unfold minOrderDegree fullDivisorDegree
  apply Finsupp.sum_nonpos
  intro P _
  exact mul_nonpos_of_nonpos_of_nonneg (divisorMin_apply_le_zero F K u v P)
    (Int.natCast_nonneg (placeDegreeFull F K P))

/-- abc 最小阶高度非负。 -/
theorem poleHeight_nonneg (u v : K) : 0 ≤ poleHeight F K u v := by
  exact neg_nonneg.mpr (minOrderDegree_nonpos F K u v)

/-- **显式坐标次数形式的 `n(n-3)e` 界**。

`he : poleHeight u v = n*e` 是坐标高度的次数塔输入；在通常几何论证中，
它来自 `deg(U/W)=n` 与映射次数 `e`。此处不把这一输入伪装成已证明的映射理论。 -/
theorem fermat_mapping_degree_bound (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) {n : ℕ} (hn : 3 ≤ n)
    (h : u ^ n + v ^ n = 1) (hW : D (u ^ n) ≠ 0) {e : ℤ}
    (he : poleHeight F K u v = (n : ℤ) * e) :
    (n : ℤ) * (n - 3) * e ≤ 2 * twoChartArithmeticGenus F K - 2 := by
  have hbound := fermat_height_bound F K D hD hDmap hu hv hn h hW
  rw [he] at hbound
  nlinarith

/-- `F(t)` 上费马幂次方程在非退化导数下不可能成立。 -/
theorem ratFunc_fermat_height_false {n : ℕ} {u v : F⟮X⟯}
    (hu : u ≠ 0) (hv : v ≠ 0) (hn : 3 ≤ n)
    (h : u ^ n + v ^ n = 1) (hW : ratFuncDerivative (F := F) (u ^ n) ≠ 0) :
    False := by
  have hbound := fermat_height_bound F F⟮X⟯
    (ratFuncDerivative (F := F)) (ratFuncDerivative_isDerivation F)
    (ratFuncDerivative_algebraMap F) hu hv hn h hW
  have hheight := poleHeight_nonneg F F⟮X⟯ u v
  rw [twoChartArithmeticGenus_ratFunc] at hbound
  have hcoeff : 0 ≤ (n : ℤ) - 3 := by omega
  have hmul : 0 ≤ ((n : ℤ) - 3) * poleHeight F F⟮X⟯ u v :=
    mul_nonneg hcoeff hheight
  linarith

/-- 若曲线的两图算术亏格低于费马曲线的亏格门槛，则不存在所设想的正次数坐标映射。

这里仍把 `e ≥ 1` 与 `h(u,v)=n*e` 显式列为输入；`g_F=(n-1)(n-2)/2`
对应的条件是 `2g_a-2 < n(n-3)`。 -/
theorem fermat_no_positive_degree_of_low_genus (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) {n : ℕ} (hn : 3 ≤ n)
    (h : u ^ n + v ^ n = 1) (hW : D (u ^ n) ≠ 0) {e : ℤ}
    (he : poleHeight F K u v = (n : ℤ) * e) (hepos : 1 ≤ e)
    (hgen : 2 * twoChartArithmeticGenus F K - 2 < (n : ℤ) * (n - 3)) : False := by
  have hbound := fermat_mapping_degree_bound F K D hD hDmap hu hv hn h hW he
  have hnonneg : 0 ≤ (n : ℤ) * (n - 3) := by
    have hn' : (3 : ℤ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hmul : (n : ℤ) * (n - 3) ≤ (n : ℤ) * (n - 3) * e := by
    nlinarith
  linarith

#print axioms ratFunc_fermat_height_false
#print axioms fermat_mapping_degree_bound
#print axioms fermat_no_positive_degree_of_low_genus

end

end FormalDerivative
