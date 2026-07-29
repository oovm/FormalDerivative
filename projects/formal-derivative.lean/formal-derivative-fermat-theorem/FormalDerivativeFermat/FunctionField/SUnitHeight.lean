import FormalDerivativeFermat.FunctionField.FermatAbcConsequences

/-!
# 一般函数域上 S-单位方程的有效高度界

对 `u + v = 1`，把 Mason–Stothers 用于 `a=u`、`b=v`、`c=1`。
若 `du ≠ 0`，则 Wronskian 非零；若 `u,v` 的真实零极点以及
`u-1=-v` 的零极点都在有限位置集 `S` 中，则三值 `0,1,∞` 上方的
离散度支撑也含于 `S`。于是

`poleDegree u ≤ sDegree S + 2*twoChartArithmeticGenus - 2`。

这里的 `S` 按 `placeDegreeFull` 加权，不是点的个数。
本文件使用两图算术亏格；与几何亏格的识别不在此装配中声称。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors
open Polynomial FunctionField

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

noncomputable section

set_option maxHeartbeats 2000000

/-- 有限位置集的加权次数；每个位置只计一次。 -/
def sDegree (S : Finset (Place F K)) : ℤ :=
  ∑ P ∈ S, (placeDegreeFull F K P : ℤ)

@[simp]
theorem sDegree_empty : sDegree F K ∅ = 0 := by
  simp [sDegree]

/-- 除子支撑恰为 `S` 时，其支撑次数就是 `sDegree S`。 -/
theorem supportDegree_eq_sDegree_of_support_eq
    (D : Place F K →₀ ℤ) {S : Finset (Place F K)} (hD : D.support = S) :
    supportDegree F K D = sDegree F K S := by
  rw [supportDegree, sDegree, hD]

/-- 若离散度除子的支撑含于 `S`，其支撑次数不超过 `sDegree S`。 -/
theorem spreadSupportDegree_le_sDegree_of_support_subset
    (u v : K) {S : Finset (Place F K)}
    (hS : (divisorSpread F K (trueDivisorFinsupp F K u)
      (trueDivisorFinsupp F K v) (trueDivisorFinsupp F K 1)).support ⊆ S) :
    spreadSupportDegree F K u v 1 ≤ sDegree F K S := by
  rw [spreadSupportDegree, supportDegree, sDegree]
  calc
    (∑ P ∈ (divisorSpread F K (trueDivisorFinsupp F K u)
        (trueDivisorFinsupp F K v) (trueDivisorFinsupp F K 1)).support,
        (placeDegreeFull F K P : ℤ)) ≤
      ∑ P ∈ S, (placeDegreeFull F K P : ℤ) := by
        exact Finset.sum_le_sum_of_subset_of_nonneg hS
          (fun P _ _ => Int.natCast_nonneg _)

/-- 对 `u+v=1`，三个阶的最小值等于 `u` 的负阶（无需幂次假设）。 -/
theorem min_orders_eq_neg_max_of_add_eq_one (a b : ℤ)
    (hrel : a ≠ b → (0 : ℤ) = min a b) :
    min a (min b 0) = -max 0 (-a) := by
  by_cases hab : a = b
  · subst b
    rw [← min_assoc, min_self]
    rcases le_total a 0 with ha | ha
    · rw [min_eq_left ha, max_eq_right (by linarith)]
      ring
    · rw [min_eq_right ha, max_eq_left (by linarith)]
      ring
  · have hmin := hrel hab
    have ha0 : 0 ≤ a := by
      rw [hmin]
      exact min_le_left _ _
    have hb0 : 0 ≤ b := by
      rw [hmin]
      exact min_le_right _ _
    rw [min_eq_right hb0, min_eq_right ha0, max_eq_left (by linarith)]
    ring

/-- 一般 `u+v=1` 在有限位置的最小阶等式。 -/
theorem sunit_divisorMin_apply_inl {u v : K} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : u + v = 1) (P : FinitePlace F K) :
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
  exact min_orders_eq_neg_max_of_add_eq_one _ _ (fun hne => by
    have hne' : placeOrderFull F K (Sum.inl P) u ≠
        placeOrderFull F K (Sum.inl P) v := by
      simpa [placeOrderFull_inl] using hne
    have hc := placeOrderFull_eq_min_of_ne F K hu hv h one_ne_zero
      (Sum.inl P) hne'
    simpa [placeOrderFull_inl, placeOrder_one] using hc)

/-- 一般 `u+v=1` 在已计入无穷远位置的最小阶等式。 -/
theorem sunit_divisorMin_apply_inr_of_mem {u v : K} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : u + v = 1) (P : InfinityPlace F K)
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
  exact min_orders_eq_neg_max_of_add_eq_one _ _ (fun hne => by
    have hne' : placeOrderFull F K (Sum.inr P) u ≠
        placeOrderFull F K (Sum.inr P) v := by
      simpa [placeOrderFull_inr] using hne
    have hc := placeOrderFull_eq_min_of_ne F K hu hv h one_ne_zero
      (Sum.inr P) hne'
    simpa [placeOrderFull_inr, infinityOrder_one] using hc)

/-- 一般 `u+v=1` 的最小阶除子等于 `u` 的负极部的相反数。 -/
theorem sunit_divisorMin_eq_neg_divisorNegPart {u v : K}
    (hu : u ≠ 0) (hv : v ≠ 0) (h : u + v = 1) :
    divisorMin F K (trueDivisorFinsupp F K u)
        (trueDivisorFinsupp F K v) (trueDivisorFinsupp F K 1) =
      -divisorNegPart F K (trueDivisorFinsupp F K u) := by
  apply Finsupp.ext
  intro P
  rcases P with P | P
  · exact sunit_divisorMin_apply_inl F K hu hv h P
  · by_cases hmem : P.asIdeal ∈
      (Ideal.span {infinityChartX F K}).primesOver (InfinityIntegers F K)
    · exact sunit_divisorMin_apply_inr_of_mem F K hu hv h P hmem
    · simp [divisorMin_apply, trueDivisorFinsupp_inr, infinityPartFinsupp_apply, hmem]

/-- 一般 `u+v=1` 的 abc 最小阶高度等于通常极点次数。 -/
theorem sunit_poleHeight_eq_poleDegree {u v : K}
    (hu : u ≠ 0) (hv : v ≠ 0) (h : u + v = 1) :
    poleHeight F K u v = poleDegree F K u := by
  have hmin : minOrderDegree F K u v 1 = -poleDegree F K u := by
    rw [minOrderDegree, sunit_divisorMin_eq_neg_divisorNegPart F K hu hv h,
      fullDivisorDegree_neg]
    rfl
  rw [poleHeight, hmin]
  ring

/-- `u,v` 的真实除子支撑均含于 `S` 时，三值离散度支撑也含于 `S`。 -/
theorem divisorSpread_support_subset_of_supports_subset
    (u v : K) {S : Finset (Place F K)}
    (huS : (trueDivisorFinsupp F K u).support ⊆ S)
    (hvS : (trueDivisorFinsupp F K v).support ⊆ S) :
    (divisorSpread F K (trueDivisorFinsupp F K u)
      (trueDivisorFinsupp F K v) (trueDivisorFinsupp F K 1)).support ⊆ S := by
  intro P hP
  by_contra hPS
  have hu0 : trueDivisorFinsupp F K u P = 0 := by
    by_contra h
    exact hPS (huS (Finsupp.mem_support_iff.mpr h))
  have hv0 : trueDivisorFinsupp F K v P = 0 := by
    by_contra h
    exact hPS (hvS (Finsupp.mem_support_iff.mpr h))
  have h10 : trueDivisorFinsupp F K (1 : K) P = 0 := by
    rw [trueDivisorFinsupp_one]
    rfl
  have hzero : divisorSpread F K (trueDivisorFinsupp F K u)
      (trueDivisorFinsupp F K v) (trueDivisorFinsupp F K 1) P = 0 := by
    rw [divisorSpread_apply, hu0, hv0, h10]
    simp
  exact (Finsupp.mem_support_iff.mp hP) hzero

/-- **S-单位高度界（弱支撑形式）**：只需三值离散度支撑含于 `S`。 -/
theorem sunit_height_bound_of_spreadSupport_subset
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) (h : u + v = 1)
    (hW : D u ≠ 0) {S : Finset (Place F K)}
    (hS : (divisorSpread F K (trueDivisorFinsupp F K u)
      (trueDivisorFinsupp F K v) (trueDivisorFinsupp F K 1)).support ⊆ S) :
    poleDegree F K u ≤ sDegree F K S + 2 * twoChartArithmeticGenus F K - 2 := by
  have hWform : D u = 1 * D u - u * D (1 : K) := by
    rw [hD.map_one]
    ring
  have hmason := mason_classical_unconditional F K D hD hDmap
    hu hv one_ne_zero h hWform hW
  have hsupport := spreadSupportDegree_le_sDegree_of_support_subset F K u v hS
  have hmin : minOrderDegree F K u v 1 = -poleDegree F K u := by
    have hheight := sunit_poleHeight_eq_poleDegree F K hu hv h
    unfold poleHeight at hheight
    linarith
  rw [hmin] at hmason
  linarith

/-- **一般曲线 S-单位高度界**：`u,v` 的零极点均在加权有限集 `S` 中。 -/
theorem sunit_height_bound_of_supports_subset
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) (h : u + v = 1)
    (hW : D u ≠ 0) {S : Finset (Place F K)}
    (huS : (trueDivisorFinsupp F K u).support ⊆ S)
    (hvS : (trueDivisorFinsupp F K v).support ⊆ S) :
    poleDegree F K u ≤ sDegree F K S + 2 * twoChartArithmeticGenus F K - 2 := by
  exact sunit_height_bound_of_spreadSupport_subset F K D hD hDmap hu hv h hW
    (divisorSpread_support_subset_of_supports_subset F K u v huS hvS)

#print axioms sunit_height_bound_of_spreadSupport_subset
#print axioms sunit_height_bound_of_supports_subset
#print axioms sunit_poleHeight_eq_poleDegree

end

end FormalDerivative
