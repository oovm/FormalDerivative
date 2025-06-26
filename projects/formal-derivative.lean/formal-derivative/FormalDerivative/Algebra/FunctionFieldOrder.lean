import FormalDerivative.Algebra.FunctionFieldComplete

/-!
# 位置阶的超度量不等式

函数域 `K/F` 的每个位置 `P` 给出阶函数 `ord_P : K → ℤ`（`0` 的阶约定为 `0`）。
本文件证明它满足非阿基米德赋值型不等式

`ord_P (x + y) ≥ min (ord_P x) (ord_P y)`（当 `x + y ≠ 0`）。

有限位置与无穷远位置分别由两个整数环的 adic 赋值给出，证明结构一致：
`val (x + y) ≤ max (val x) (val y)` 经过 `WithZero.log` 转成阶的 `min` 形式。

由加法关系 `a + b = c` 得到三个直接推论，它们是 Mason–Stothers 逐位置局部计数的
代数入口：

* `placeOrderFull_min_three_eq_min_two`：`min{ord a, ord b, ord c} = min{ord a, ord b}`；
* `placeOrderFull_eq_min_of_ne`：若 `ord a ≠ ord b`，则 `ord c = min{ord a, ord b}`
  （此时 `c` 的阶不高于二者，是“无抵消”情形）；
* `placeOrderFull_max_three_eq_max_two_of_ne`：同一假设下三值最大等于两个加项的最大。

后续除子比较（`div(abc)` 对 `div(rad(abc))`）只需阶的乘法加性与这三个引理。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors
open Polynomial FunctionField

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

noncomputable section

set_option maxHeartbeats 1000000

/-! ## 有限位置 -/

omit [Algebra F K] [IsScalarTower F F⟮X⟯ K] in
/-- 有限位置处阶的符号不变性：`ord (-x) = ord x`。 -/
@[simp]
theorem placeOrder_neg (P : FinitePlace F K) (x : K) :
    placeOrder F K P (-x) = placeOrder F K P x := by
  rw [placeOrder, placeOrder, Valuation.map_neg]

omit [Algebra F K] [IsScalarTower F F⟮X⟯ K] in
/-- **有限位置阶的超度量不等式**：`ord (x + y) ≥ min (ord x) (ord y)`。 -/
theorem placeOrder_add_ge_min (P : FinitePlace F K) {x y : K} (hxy : x + y ≠ 0) :
    min (placeOrder F K P x) (placeOrder F K P y) ≤ placeOrder F K P (x + y) := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [zero_add]
    simp
  rcases eq_or_ne y 0 with rfl | hy
  · rw [add_zero]
    simp
  have hvx : P.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  have hvy : P.valuation K y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  have hvxy : P.valuation K (x + y) ≠ 0 := (Valuation.ne_zero_iff _).mpr hxy
  have hvmax : max (P.valuation K x) (P.valuation K y) ≠ 0 := by
    rcases le_total (P.valuation K x) (P.valuation K y) with h | h
    · rw [max_eq_right h]; exact hvy
    · rw [max_eq_left h]; exact hvx
  have hle : P.valuation K (x + y) ≤ max (P.valuation K x) (P.valuation K y) :=
    Valuation.map_add (P.valuation K) x y
  have hmaxlog : WithZero.log (max (P.valuation K x) (P.valuation K y)) =
      max (WithZero.log (P.valuation K x)) (WithZero.log (P.valuation K y)) := by
    rcases le_total (P.valuation K x) (P.valuation K y) with h | h
    · rw [max_eq_right h, max_eq_right ((WithZero.log_le_log hvx hvy).mpr h)]
    · rw [max_eq_left h, max_eq_left ((WithZero.log_le_log hvy hvx).mpr h)]
  have hlog : WithZero.log (P.valuation K (x + y)) ≤
      max (WithZero.log (P.valuation K x)) (WithZero.log (P.valuation K y)) := by
    rw [← hmaxlog]
    exact (WithZero.log_le_log hvxy hvmax).mpr hle
  have hmin : min (-(WithZero.log (P.valuation K x))) (-(WithZero.log (P.valuation K y))) =
      -max (WithZero.log (P.valuation K x)) (WithZero.log (P.valuation K y)) := by
    rcases le_total (P.valuation K x) (P.valuation K y) with h | h
    · rw [max_eq_right ((WithZero.log_le_log hvx hvy).mpr h),
        min_eq_right (neg_le_neg ((WithZero.log_le_log hvx hvy).mpr h))]
    · rw [max_eq_left ((WithZero.log_le_log hvy hvx).mpr h),
        min_eq_left (neg_le_neg ((WithZero.log_le_log hvy hvx).mpr h))]
  rw [placeOrder, placeOrder, placeOrder, hmin]
  exact neg_le_neg hlog

/-! ## 无穷远位置 -/

/-- 无穷远位置处阶的符号不变性。 -/
@[simp]
theorem infinityOrder_neg (P : InfinityPlace F K) (x : K) :
    infinityOrder F K P (-x) = infinityOrder F K P x := by
  rw [infinityOrder, infinityOrder, Valuation.map_neg]

/-- **无穷远位置阶的超度量不等式**。 -/
theorem infinityOrder_add_ge_min (P : InfinityPlace F K) {x y : K} (hxy : x + y ≠ 0) :
    min (infinityOrder F K P x) (infinityOrder F K P y) ≤ infinityOrder F K P (x + y) := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [zero_add]
    simp
  rcases eq_or_ne y 0 with rfl | hy
  · rw [add_zero]
    simp
  have hvx : P.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  have hvy : P.valuation K y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  have hvxy : P.valuation K (x + y) ≠ 0 := (Valuation.ne_zero_iff _).mpr hxy
  have hvmax : max (P.valuation K x) (P.valuation K y) ≠ 0 := by
    rcases le_total (P.valuation K x) (P.valuation K y) with h | h
    · rw [max_eq_right h]; exact hvy
    · rw [max_eq_left h]; exact hvx
  have hle : P.valuation K (x + y) ≤ max (P.valuation K x) (P.valuation K y) :=
    Valuation.map_add (P.valuation K) x y
  have hmaxlog : WithZero.log (max (P.valuation K x) (P.valuation K y)) =
      max (WithZero.log (P.valuation K x)) (WithZero.log (P.valuation K y)) := by
    rcases le_total (P.valuation K x) (P.valuation K y) with h | h
    · rw [max_eq_right h, max_eq_right ((WithZero.log_le_log hvx hvy).mpr h)]
    · rw [max_eq_left h, max_eq_left ((WithZero.log_le_log hvy hvx).mpr h)]
  have hlog : WithZero.log (P.valuation K (x + y)) ≤
      max (WithZero.log (P.valuation K x)) (WithZero.log (P.valuation K y)) := by
    rw [← hmaxlog]
    exact (WithZero.log_le_log hvxy hvmax).mpr hle
  have hmin : min (-(WithZero.log (P.valuation K x))) (-(WithZero.log (P.valuation K y))) =
      -max (WithZero.log (P.valuation K x)) (WithZero.log (P.valuation K y)) := by
    rcases le_total (P.valuation K x) (P.valuation K y) with h | h
    · rw [max_eq_right ((WithZero.log_le_log hvx hvy).mpr h),
        min_eq_right (neg_le_neg ((WithZero.log_le_log hvx hvy).mpr h))]
    · rw [max_eq_left ((WithZero.log_le_log hvy hvx).mpr h),
        min_eq_left (neg_le_neg ((WithZero.log_le_log hvy hvx).mpr h))]
  rw [infinityOrder, infinityOrder, infinityOrder, hmin]
  exact neg_le_neg hlog

/-! ## 完整位置 -/

/-- **完整位置阶的超度量不等式**：`ord (x + y) ≥ min (ord x) (ord y)`。 -/
theorem placeOrderFull_add_ge_min (P : Place F K) {x y : K} (hxy : x + y ≠ 0) :
    min (placeOrderFull F K P x) (placeOrderFull F K P y) ≤
      placeOrderFull F K P (x + y) := by
  rcases P with P | P
  · exact placeOrder_add_ge_min F K P hxy
  · exact infinityOrder_add_ge_min F K P hxy

/-- 完整位置处阶的符号不变性。 -/
@[simp]
theorem placeOrderFull_neg (P : Place F K) (x : K) :
    placeOrderFull F K P (-x) = placeOrderFull F K P x := by
  rcases P with P | P
  · exact placeOrder_neg F K P x
  · exact infinityOrder_neg F K P x

/-! ## 加法关系 `a + b = c` 下的三值比较 -/

/-- 加法关系下，三值最小等于两个加项的最小。

证明只用超度量不等式：`ord c ≥ min (ord a) (ord b)`，于是三个数的最小值由
`a, b` 决定。 -/
theorem placeOrderFull_min_three_eq_min_two {a b c : K} (h : a + b = c) (hc : c ≠ 0)
    (P : Place F K) :
    min (placeOrderFull F K P a) (min (placeOrderFull F K P b) (placeOrderFull F K P c)) =
      min (placeOrderFull F K P a) (placeOrderFull F K P b) := by
  have hle : min (placeOrderFull F K P a) (placeOrderFull F K P b) ≤
      placeOrderFull F K P c := by
    have hstep := placeOrderFull_add_ge_min F K P (x := a) (y := b) (by rw [h]; exact hc)
    rwa [h] at hstep
  rw [← min_assoc]
  exact min_eq_left hle

/-- 若两个加项的阶不同，则和的阶等于二者较小者（无抵消情形）。 -/
theorem placeOrderFull_eq_min_of_ne {a b c : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a + b = c) (hc : c ≠ 0) (P : Place F K)
    (hne : placeOrderFull F K P a ≠ placeOrderFull F K P b) :
    placeOrderFull F K P c =
      min (placeOrderFull F K P a) (placeOrderFull F K P b) := by
  have hle : min (placeOrderFull F K P a) (placeOrderFull F K P b) ≤
      placeOrderFull F K P c := by
    have hstep := placeOrderFull_add_ge_min F K P (x := a) (y := b) (by rw [h]; exact hc)
    rwa [h] at hstep
  -- `b = c + (-a)` 与 `a = c + (-b)` 两条超度量不等式给出反向控制。
  have hb_eq : c + (-a) = b := by rw [← h]; ring
  have hstep : min (placeOrderFull F K P c) (placeOrderFull F K P a) ≤
      placeOrderFull F K P b := by
    have h1 := placeOrderFull_add_ge_min F K P (x := c) (y := -a) (by rw [hb_eq]; exact hb)
    rwa [placeOrderFull_neg, hb_eq] at h1
  have ha_eq : c + (-b) = a := by rw [← h]; ring
  have hstep2 : min (placeOrderFull F K P c) (placeOrderFull F K P b) ≤
      placeOrderFull F K P a := by
    have h1 := placeOrderFull_add_ge_min F K P (x := c) (y := -b) (by rw [ha_eq]; exact ha)
    rwa [placeOrderFull_neg, ha_eq] at h1
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · rw [min_eq_left hlt.le] at hle ⊢
    refine le_antisymm ?_ hle
    by_contra hcon
    have hcon' : placeOrderFull F K P a < placeOrderFull F K P c := not_le.mp hcon
    have hcb : placeOrderFull F K P c < placeOrderFull F K P b := by
      by_contra hcon2
      have hcon2' : placeOrderFull F K P b ≤ placeOrderFull F K P c := not_lt.mp hcon2
      rw [min_eq_right hcon2'] at hstep2
      exact absurd hstep2 (not_le.mpr hlt)
    rw [min_eq_left hcb.le] at hstep2
    exact absurd hstep2 (not_le.mpr hcon')
  · rw [min_eq_right hlt.le] at hle ⊢
    refine le_antisymm ?_ hle
    by_contra hcon
    have hcon' : placeOrderFull F K P b < placeOrderFull F K P c := not_le.mp hcon
    have hca : placeOrderFull F K P c < placeOrderFull F K P a := by
      by_contra hcon2
      have hcon2' : placeOrderFull F K P a ≤ placeOrderFull F K P c := not_lt.mp hcon2
      rw [min_eq_right hcon2'] at hstep
      exact absurd hstep (not_le.mpr hlt)
    rw [min_eq_left hca.le] at hstep
    exact absurd hstep (not_le.mpr hcon')

/-- 无抵消情形下，三值最大等于两个加项的最大。 -/
theorem placeOrderFull_max_three_eq_max_two_of_ne {a b c : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a + b = c) (hc : c ≠ 0) (P : Place F K)
    (hne : placeOrderFull F K P a ≠ placeOrderFull F K P b) :
    max (placeOrderFull F K P a) (max (placeOrderFull F K P b) (placeOrderFull F K P c)) =
      max (placeOrderFull F K P a) (placeOrderFull F K P b) := by
  have hcmin := placeOrderFull_eq_min_of_ne F K ha hb h hc P hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hvc : placeOrderFull F K P c = placeOrderFull F K P a := by
      rw [hcmin, min_eq_left hlt.le]
    rw [hvc, max_comm (placeOrderFull F K P b) (placeOrderFull F K P a), ← max_assoc,
      max_self]
  · have hvc : placeOrderFull F K P c = placeOrderFull F K P b := by
      rw [hcmin, min_eq_right hlt.le]
    rw [hvc, max_self]

/-- 无抵消情形下的离散度：`max - min = |ord a - ord b|`。 -/
theorem placeOrderFull_spread_of_ne {a b c : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a + b = c) (hc : c ≠ 0) (P : Place F K)
    (hne : placeOrderFull F K P a ≠ placeOrderFull F K P b) :
    max (placeOrderFull F K P a) (max (placeOrderFull F K P b) (placeOrderFull F K P c)) -
        min (placeOrderFull F K P a) (min (placeOrderFull F K P b) (placeOrderFull F K P c)) =
      max (placeOrderFull F K P a - placeOrderFull F K P b)
        (placeOrderFull F K P b - placeOrderFull F K P a) := by
  have hcmin := placeOrderFull_eq_min_of_ne F K ha hb h hc P hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hvc : placeOrderFull F K P c = placeOrderFull F K P a := by
      rw [hcmin, min_eq_left hlt.le]
    have hmax : max (placeOrderFull F K P a)
        (max (placeOrderFull F K P b) (placeOrderFull F K P c)) =
        placeOrderFull F K P b := by
      rw [hvc, max_comm (placeOrderFull F K P b) (placeOrderFull F K P a), ← max_assoc,
        max_self, max_eq_right hlt.le]
    have hmin : min (placeOrderFull F K P a)
        (min (placeOrderFull F K P b) (placeOrderFull F K P c)) =
        placeOrderFull F K P a := by
      rw [hvc, min_comm (placeOrderFull F K P b) (placeOrderFull F K P a), ← min_assoc,
        min_self, min_eq_left hlt.le]
    rw [hmax, hmin,
      max_eq_right (by linarith : placeOrderFull F K P a - placeOrderFull F K P b ≤
        placeOrderFull F K P b - placeOrderFull F K P a)]
  · have hvc : placeOrderFull F K P c = placeOrderFull F K P b := by
      rw [hcmin, min_eq_right hlt.le]
    have hmax : max (placeOrderFull F K P a)
        (max (placeOrderFull F K P b) (placeOrderFull F K P c)) =
        placeOrderFull F K P a := by
      rw [hvc, max_self, max_eq_left hlt.le]
    have hmin : min (placeOrderFull F K P a)
        (min (placeOrderFull F K P b) (placeOrderFull F K P c)) =
        placeOrderFull F K P b := by
      rw [hvc, min_self, min_eq_right hlt.le]
    rw [hmax, hmin,
      max_eq_left (by linarith : placeOrderFull F K P b - placeOrderFull F K P a ≤
        placeOrderFull F K P a - placeOrderFull F K P b)]

end

end FormalDerivative
