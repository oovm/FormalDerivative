import FormalDerivativeFermat.FunctionField.SUnitHeight

/-!
# 幂和、幂差归一化方程的函数域高度界

把 S-单位定理用于 `X^l + Y^m = 1` 或 `X^l - Y^m = 1`。
在 `D(X^l) ≠ 0`、指数为正且 `X,Y` 的真实除子支撑含于 `S` 时，
两个坐标的极点高度都受到同一个 Mason 上界控制：

`l * poleDegree X ≤ sDegree S + 2g_a - 2`，
`m * poleDegree Y ≤ sDegree S + 2g_a - 2`。

这不是“任意函数域中的 X,Y 必为常数”：公共函数因子可以放大原方程的坐标。
若进一步指定射影/本原归一化或映射次数，才能读出相应的无解或次数结论。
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

/-- 负元的真实除子不变，因为所有位置阶在负元下不变。 -/
theorem trueDivisorFinsupp_neg {x : K} (hx : x ≠ 0) :
    trueDivisorFinsupp F K (-x) = trueDivisorFinsupp F K x := by
  apply Finsupp.ext
  intro P
  rcases P with P | P
  · simp only [trueDivisorFinsupp_inl]
    rw [principalDivisor_eq_placeOrder F K P (neg_ne_zero.mpr hx),
      principalDivisor_eq_placeOrder F K P hx, placeOrder_neg]
  · simp only [trueDivisorFinsupp_inr, infinityPartFinsupp_apply]
    split_ifs with hmem
    · rw [infinityPrincipalDivisor_eq_infinityOrder F K P (neg_ne_zero.mpr hx),
        infinityPrincipalDivisor_eq_infinityOrder F K P hx, infinityOrder_neg]
    · rfl

/-- 幂的真实除子支撑包含于底数的支撑。 -/
theorem trueDivisorFinsupp_pow_support_subset {x : K} (hx : x ≠ 0) (n : ℕ) :
    (trueDivisorFinsupp F K (x ^ n)).support ⊆
      (trueDivisorFinsupp F K x).support := by
  intro P hP
  have hpow : trueDivisorFinsupp F K (x ^ n) P ≠ 0 :=
    Finsupp.mem_support_iff.mp hP
  rw [trueDivisorFinsupp_pow_apply F K hx n P] at hpow
  exact Finsupp.mem_support_iff.mpr (fun hx0 => hpow (by rw [hx0, mul_zero]))

/-- 非负整数数乘与除子负极部可交换。 -/
theorem divisorNegPart_nsmul (n : ℕ) (D : Place F K →₀ ℤ) :
    divisorNegPart F K (n • D) = n • divisorNegPart F K D := by
  apply Finsupp.ext
  intro P
  simp only [divisorNegPart_apply, Finsupp.smul_apply, nsmul_eq_mul]
  have hn : 0 ≤ (n : ℤ) := by positivity
  have hid : -((n : ℤ) * D P) = (n : ℤ) * (-D P) := by ring
  rw [hid, ← mul_zero (n : ℤ), mul_max_of_nonneg _ _ hn]
  simp

/-- 极点次数在取 `n` 次幂时乘以 `n`。 -/
theorem poleDegree_pow {x : K} (hx : x ≠ 0) (n : ℕ) :
    poleDegree F K (x ^ n) = n * poleDegree F K x := by
  rw [poleDegree, trueDivisorFinsupp_pow F K hx, divisorNegPart_nsmul,
    fullDivisorDegree_nsmul]
  rfl

/-- 负元的极点次数不变。 -/
theorem poleDegree_neg {x : K} (hx : x ≠ 0) :
    poleDegree F K (-x) = poleDegree F K x := by
  rw [poleDegree, trueDivisorFinsupp_neg F K hx]
  rfl

/-- S-单位方程两端的极点高度都受同一上界控制。 -/
theorem sunit_poleDegree_bounds
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) (h : u + v = 1)
    (hW : D u ≠ 0) {S : Finset (Place F K)}
    (huS : (trueDivisorFinsupp F K u).support ⊆ S)
    (hvS : (trueDivisorFinsupp F K v).support ⊆ S) :
    poleDegree F K u ≤ sDegree F K S + 2 * twoChartArithmeticGenus F K - 2 ∧
      poleDegree F K v ≤ sDegree F K S + 2 * twoChartArithmeticGenus F K - 2 := by
  have hDsum := hD.map_add u v
  rw [h, hD.map_one] at hDsum
  have hWv : D v ≠ 0 := by
    intro hzero
    rw [hzero, add_zero] at hDsum
    exact hW hDsum.symm
  constructor
  · exact sunit_height_bound_of_supports_subset F K D hD hDmap hu hv h hW huS hvS
  · have hswap : v + u = 1 := by rw [add_comm]; exact h
    exact sunit_height_bound_of_supports_subset F K D hD hDmap hv hu hswap hWv hvS huS

/-- `X^l + Y^m = 1` 的幂和高度界。 -/
theorem sum_powers_height_bounds
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    {X Y : K} (hX : X ≠ 0) (hY : Y ≠ 0) {l m : ℕ} (_hl : 1 ≤ l) (_hm : 1 ≤ m)
    (h : X ^ l + Y ^ m = 1) (hW : D (X ^ l) ≠ 0)
    {S : Finset (Place F K)}
    (hXS : (trueDivisorFinsupp F K X).support ⊆ S)
    (hYS : (trueDivisorFinsupp F K Y).support ⊆ S) :
    (l : ℤ) * poleDegree F K X ≤
        sDegree F K S + 2 * twoChartArithmeticGenus F K - 2 ∧
      (m : ℤ) * poleDegree F K Y ≤
        sDegree F K S + 2 * twoChartArithmeticGenus F K - 2 := by
  have hXl : X ^ l ≠ 0 := pow_ne_zero l hX
  have hYm : Y ^ m ≠ 0 := pow_ne_zero m hY
  have hXlS := trueDivisorFinsupp_pow_support_subset F K hX l |>.trans hXS
  have hYmS := trueDivisorFinsupp_pow_support_subset F K hY m |>.trans hYS
  have hb := sunit_poleDegree_bounds F K D hD hDmap hXl hYm h hW hXlS hYmS
  rw [poleDegree_pow F K hX l, poleDegree_pow F K hY m] at hb
  exact hb

/-- `X^l - Y^m = 1` 的幂差（Catalan 型）高度界。 -/
theorem difference_powers_height_bounds
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    {X Y : K} (hX : X ≠ 0) (hY : Y ≠ 0) {l m : ℕ} (_hl : 1 ≤ l) (_hm : 1 ≤ m)
    (h : X ^ l - Y ^ m = 1) (hW : D (X ^ l) ≠ 0)
    {S : Finset (Place F K)}
    (hXS : (trueDivisorFinsupp F K X).support ⊆ S)
    (hYS : (trueDivisorFinsupp F K Y).support ⊆ S) :
    (l : ℤ) * poleDegree F K X ≤
        sDegree F K S + 2 * twoChartArithmeticGenus F K - 2 ∧
      (m : ℤ) * poleDegree F K Y ≤
        sDegree F K S + 2 * twoChartArithmeticGenus F K - 2 := by
  have hXl : X ^ l ≠ 0 := pow_ne_zero l hX
  have hYm : Y ^ m ≠ 0 := pow_ne_zero m hY
  have hV : -(Y ^ m) ≠ 0 := neg_ne_zero.mpr hYm
  have hsum : X ^ l + -(Y ^ m) = 1 := by
    rw [← h]
    ring
  have hXlS := trueDivisorFinsupp_pow_support_subset F K hX l |>.trans hXS
  have hYmS := trueDivisorFinsupp_pow_support_subset F K hY m |>.trans hYS
  have hVS : (trueDivisorFinsupp F K (-(Y ^ m))).support ⊆ S := by
    rw [trueDivisorFinsupp_neg F K hYm]
    exact hYmS
  have hb := sunit_poleDegree_bounds F K D hD hDmap hXl hV hsum hW hXlS hVS
  have hsecond : poleDegree F K (-(Y ^ m)) = (m : ℤ) * poleDegree F K Y := by
    rw [poleDegree_neg F K hYm, poleDegree_pow F K hY m]
  rw [poleDegree_pow F K hX l, hsecond] at hb
  exact hb

#print axioms sum_powers_height_bounds
#print axioms difference_powers_height_bounds
#print axioms poleDegree_pow

end

end FormalDerivative
