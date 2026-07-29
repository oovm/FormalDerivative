import FormalDerivativeFermat.FunctionField.FermatAbcHeight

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

/-- 费马关系下三个阶的最小值只由 `u` 的负阶决定。 -/
theorem min_fermat_orders_eq_neg_max (a b : ℤ) {n : ℕ} (hn : 3 ≤ n)
    (hrel : (n : ℤ) * a ≠ (n : ℤ) * b →
      (0 : ℤ) = min ((n : ℤ) * a) ((n : ℤ) * b)) :
    min a (min b 0) = -max 0 (-a) := by
  have hn0 : (n : ℤ) ≠ 0 := by
    have : 0 < n := by omega
    positivity
  by_cases hab : (n : ℤ) * a = (n : ℤ) * b
  · have hab' : a = b := mul_left_cancel₀ hn0 hab
    subst b
    rw [← min_assoc, min_self]
    rcases le_total a 0 with ha | ha
    · rw [min_eq_left ha, max_eq_right (by linarith)]
      ring
    · rw [min_eq_right ha, max_eq_left (by linarith)]
      ring
  · have hmin := hrel hab
    have ha0 : 0 ≤ (n : ℤ) * a := by
      rw [hmin]
      exact min_le_left _ _
    have hb0 : 0 ≤ (n : ℤ) * b := by
      rw [hmin]
      exact min_le_right _ _
    have ha : 0 ≤ a := by nlinarith
    have hb : 0 ≤ b := by nlinarith
    rw [min_eq_right hb, min_eq_right ha, max_eq_left (by linarith)]
    ring

/-- 费马解在有限位置的逐点最小阶。 -/
theorem fermat_divisorMin_apply_inl {u v : K} (hu : u ≠ 0) (hv : v ≠ 0)
    {n : ℕ} (hn : 3 ≤ n) (h : u ^ n + v ^ n = 1) (P : FinitePlace F K) :
    divisorMin F K (trueDivisorFinsupp F K u)
        (trueDivisorFinsupp F K v) (trueDivisorFinsupp F K 1) (Sum.inl P) =
      -max 0 (-(trueDivisorFinsupp F K u (Sum.inl P))) := by
  simp only [divisorMin_apply, trueDivisorFinsupp_inl]
  rw [principalDivisor_eq_placeOrder F K P hu,
    principalDivisor_eq_placeOrder F K P hv]
  have h1 : principalDivisor F K (1 : K) P = 0 := by simp
  rw [h1]
  change min (placeOrder F K P u) (min (placeOrder F K P v) 0) =
    -max 0 (-(placeOrder F K P u))
  exact min_fermat_orders_eq_neg_max (placeOrder F K P u) (placeOrder F K P v) hn
    (fun hne => by
      have hne' : placeOrderFull F K (Sum.inl P) (u ^ n) ≠
          placeOrderFull F K (Sum.inl P) (v ^ n) := by
        simpa [placeOrderFull_inl, placeOrder_pow F K P hu n,
          placeOrder_pow F K P hv n] using hne
      have hc := placeOrderFull_eq_min_of_ne F K (pow_ne_zero n hu)
        (pow_ne_zero n hv) h one_ne_zero (Sum.inl P) hne'
      simpa [placeOrderFull_inl, placeOrder_pow F K P hu n,
        placeOrder_pow F K P hv n, placeOrder_one] using hc)

/-- 费马解在已计入无穷远位置的逐点最小阶。 -/
theorem fermat_divisorMin_apply_inr_of_mem {u v : K} (hu : u ≠ 0) (hv : v ≠ 0)
    {n : ℕ} (hn : 3 ≤ n) (h : u ^ n + v ^ n = 1) (P : InfinityPlace F K)
    (hmem : P.asIdeal ∈
      (Ideal.span {infinityChartX F K}).primesOver (InfinityIntegers F K)) :
    divisorMin F K (trueDivisorFinsupp F K u)
        (trueDivisorFinsupp F K v) (trueDivisorFinsupp F K 1) (Sum.inr P) =
      -max 0 (-(trueDivisorFinsupp F K u (Sum.inr P))) := by
  simp only [divisorMin_apply, trueDivisorFinsupp_inr, infinityPartFinsupp_apply,
    if_pos hmem]
  rw [infinityPrincipalDivisor_eq_infinityOrder F K P hu,
    infinityPrincipalDivisor_eq_infinityOrder F K P hv]
  have h1 : infinityPrincipalDivisor F K (1 : K) P = 0 := by
    have hzero := congrArg (fun D : Place F K →₀ ℤ => D (Sum.inr P))
      (trueDivisorFinsupp_one F K)
    simpa [trueDivisorFinsupp_inr, infinityPartFinsupp_apply, hmem] using hzero
  rw [h1]
  change min (infinityOrder F K P u) (min (infinityOrder F K P v) 0) =
    -max 0 (-(infinityOrder F K P u))
  exact min_fermat_orders_eq_neg_max (infinityOrder F K P u)
    (infinityOrder F K P v) hn (fun hne => by
      have hne' : placeOrderFull F K (Sum.inr P) (u ^ n) ≠
          placeOrderFull F K (Sum.inr P) (v ^ n) := by
        simpa [placeOrderFull_inr, infinityOrder_pow F K P hu n,
          infinityOrder_pow F K P hv n] using hne
      have hc := placeOrderFull_eq_min_of_ne F K (pow_ne_zero n hu)
        (pow_ne_zero n hv) h one_ne_zero (Sum.inr P) hne'
      simpa [placeOrderFull_inr, infinityOrder_pow F K P hu n,
        infinityOrder_pow F K P hv n, infinityOrder_one] using hc)

/-- 除子的负极部：逐点 `max 0 (-D P)`。 -/
noncomputable def divisorNegPart (D : Place F K →₀ ℤ) : Place F K →₀ ℤ :=
  Finsupp.ofSupportFinite (fun P => max 0 (-D P)) (by
    refine Set.Finite.subset D.support.finite_toSet ?_
    intro P hP
    simp only [Finset.mem_coe, Finsupp.mem_support_iff]
    intro hD
    apply hP
    simp [hD])

@[simp]
theorem divisorNegPart_apply (D : Place F K →₀ ℤ) (P : Place F K) :
    divisorNegPart F K D P = max 0 (-D P) :=
  congrFun Finsupp.ofSupportFinite_coe P

/-- 费马解的最小阶除子等于 `u` 的负极部的相反数。 -/
theorem divisorMin_eq_neg_divisorNegPart {u v : K} (hu : u ≠ 0) (hv : v ≠ 0)
    {n : ℕ} (hn : 3 ≤ n) (h : u ^ n + v ^ n = 1) :
    divisorMin F K (trueDivisorFinsupp F K u)
        (trueDivisorFinsupp F K v) (trueDivisorFinsupp F K 1) =
      -divisorNegPart F K (trueDivisorFinsupp F K u) := by
  apply Finsupp.ext
  intro P
  rcases P with P | P
  · exact fermat_divisorMin_apply_inl F K hu hv hn h P
  · by_cases hmem : P.asIdeal ∈
      (Ideal.span {infinityChartX F K}).primesOver (InfinityIntegers F K)
    · exact fermat_divisorMin_apply_inr_of_mem F K hu hv hn h P hmem
    · simp [divisorMin_apply, trueDivisorFinsupp_inr, infinityPartFinsupp_apply, hmem]

/-- 通常的真实极点次数：`u` 的真实除子负极部的加权次数。 -/
noncomputable def poleDegree (u : K) : ℤ :=
  fullDivisorDegree F K (divisorNegPart F K (trueDivisorFinsupp F K u))

/-- 在费马关系下，abc 最小阶高度等于通常的极点次数。 -/
theorem poleHeight_eq_poleDegree {u v : K} (hu : u ≠ 0) (hv : v ≠ 0)
    {n : ℕ} (hn : 3 ≤ n) (h : u ^ n + v ^ n = 1) :
    poleHeight F K u v = poleDegree F K u := by
  have hmin : minOrderDegree F K u v 1 = -poleDegree F K u := by
    rw [minOrderDegree, divisorMin_eq_neg_divisorNegPart F K hu hv hn h,
      fullDivisorDegree_neg]
    rfl
  rw [poleHeight, hmin]
  ring

#print axioms poleHeight_eq_poleDegree

/-- 用通常极点次数书写的费马高度界：`(n-3)·poleDegree u ≤ 2g_a-2`。 -/
theorem fermat_poleDegree_bound (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) {n : ℕ} (hn : 3 ≤ n)
    (h : u ^ n + v ^ n = 1) (hW : D (u ^ n) ≠ 0) :
    ((n : ℤ) - 3) * poleDegree F K u ≤
      2 * twoChartArithmeticGenus F K - 2 := by
  have hbound := functionField_fermat_height_bound F K D hD hDmap hu hv hn h hW
  rwa [poleHeight_eq_poleDegree F K hu hv hn h] at hbound

/-- **显式坐标次数形式的 `n(n-3)e` 界**。

`he : poleDegree u = n*e` 是通常坐标高度的次数塔输入；在通常几何论证中，
它来自 `deg(U/W)=n` 与映射次数 `e`。此处不把这一输入伪装成已证明的映射理论。 -/
theorem fermat_mapping_degree_bound (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) {n : ℕ} (hn : 3 ≤ n)
    (h : u ^ n + v ^ n = 1) (hW : D (u ^ n) ≠ 0) {e : ℤ}
    (he : poleDegree F K u = (n : ℤ) * e) :
    (n : ℤ) * (n - 3) * e ≤ 2 * twoChartArithmeticGenus F K - 2 := by
  have hbound := fermat_poleDegree_bound F K D hD hDmap hu hv hn h hW
  rw [he] at hbound
  nlinarith

/-- `F(t)` 上费马幂次方程在非退化导数下不可能成立。 -/
theorem ratFunc_fermat_height_false {n : ℕ} {u v : F⟮X⟯}
    (hu : u ≠ 0) (hv : v ≠ 0) (hn : 3 ≤ n)
    (h : u ^ n + v ^ n = 1) (hW : ratFuncDerivative (F := F) (u ^ n) ≠ 0) :
    False := by
  have hbound := functionField_fermat_height_bound F F⟮X⟯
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
    (he : poleDegree F K u = (n : ℤ) * e) (hepos : 1 ≤ e)
    (hgen : 2 * twoChartArithmeticGenus F K - 2 < (n : ℤ) * (n - 3)) : False := by
  have hbound := fermat_mapping_degree_bound F K D hD hDmap hu hv hn h hW he
  have hnonneg : 0 ≤ (n : ℤ) * (n - 3) := by
    have hn' : (3 : ℤ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hmul : (n : ℤ) * (n - 3) ≤ (n : ℤ) * (n - 3) * e := by
    nlinarith
  linarith

#print axioms ratFunc_fermat_height_false
#print axioms fermat_poleDegree_bound
#print axioms fermat_mapping_degree_bound
#print axioms fermat_no_positive_degree_of_low_genus

end

end FormalDerivative
