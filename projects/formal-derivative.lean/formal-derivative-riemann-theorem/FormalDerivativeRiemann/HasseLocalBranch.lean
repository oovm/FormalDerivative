import FormalDerivativeRiemann.HasseLocalNonbranch

/-!
# 分支点的局部参数传递

对 `E: y² = M(x)`，取分支点 `a ∈ {0,1,2}`、`b=0`。此时 `M(a)=0`，
`M'(a) ≠ 0`，局部参数为 `v = y`，并有

`x - a = M'(a)⁻¹ y² + O(y⁴)`。

本文件定义 `c2 = M'(a)⁻¹`，并对 `F=A(x)+yB(x)` 给出

* `Floc0B = A(a)`；
* `Floc1B = B(a)`；
* `Floc2B = A^{[1]}(a) · c2`；

以及阶 `1`、`2` 的截断 Hasse 判据。这里仍使用 `HasseOrder` 的截断数据，
不构造完整函数域局部环。
-/

namespace FormalDerivativeRiemann

open Polynomial

variable {F : Type*} [Field F] [DecidableEq F] [CharP F 5]

/-- `M'(a)` 对 `M=X(X-1)(X-2)` 的取值公式。 -/
theorem hcoeff_M_one (a : F) :
    hcoeff (M2P (F := F)) a 1 = 3 * a ^ 2 - 6 * a + 2 := by
  unfold hcoeff M2P
  rw [hasseDeriv_one]
  simp [derivative_mul]
  ring

/-- 分支点 `a ∈ {0,1,2}` 处 `M(a)=0`。 -/
theorem M_eval_zero_of_mem_roots {a : F} (ha : a ∈ roots2 (F := F)) :
    (M2P (F := F)).eval a = 0 := by
  simp [roots2] at ha
  rcases ha with rfl | rfl | rfl <;> simp [M2P]

/-- 分支点处 `M'(a) ≠ 0`。 -/
theorem M_hasse_one_ne_zero_of_mem_roots {a : F}
    (ha : a ∈ roots2 (F := F)) :
    hcoeff (M2P (F := F)) a 1 ≠ 0 := by
  rw [hcoeff_M_one]
  simp [roots2] at ha
  rcases ha with rfl | rfl | rfl
  · norm_num [two_ne_zero_hasse]
  · norm_num [show (-1 : F) ≠ 0 from neg_ne_zero.mpr one_ne_zero]
  · norm_num [two_ne_zero_hasse]

/-- 分支点上方只有 `b=0`。 -/
theorem branch_b_eq_zero {a b : F} (ha : a ∈ roots2 (F := F))
    (hb : b ^ 2 = (M2P (F := F)).eval a) : b = 0 := by
  have hM : (M2P (F := F)).eval a = 0 := M_eval_zero_of_mem_roots ha
  have h : b ^ 2 = 0 := by rw [hb, hM]
  have h' : b * b = 0 := by simpa [pow_two] using h
  exact mul_self_eq_zero.mp h'

/-- `x-a` 在 `y` 坐标下的二次系数 `M'(a)⁻¹`。 -/
noncomputable def c2 (a : F) : F :=
  (hcoeff (M2P (F := F)) a 1)⁻¹

/-- `M'(a) · c2 = 1`。 -/
theorem c2_spec {a : F} (hM' : hcoeff (M2P (F := F)) a 1 ≠ 0) :
    hcoeff (M2P (F := F)) a 1 * c2 a = 1 := by
  unfold c2
  exact mul_inv_cancel₀ hM'

/-- 分支点处 `F` 的零阶系数 `A(a)`。 -/
noncomputable def Floc0B (f : CurveFun (F := F)) (a : F) : F :=
  f.a.eval a

/-- 分支点处 `F` 的一阶系数 `B(a)`。 -/
noncomputable def Floc1B (f : CurveFun (F := F)) (a : F) : F :=
  f.b.eval a

/-- 分支点处 `F` 的二阶系数 `A^{[1]}(a) · M'(a)⁻¹`。 -/
noncomputable def Floc2B (f : CurveFun (F := F)) (a : F) : F :=
  hcoeff f.a a 1 * c2 a

/-- 分支点的截断局部系数序列。 -/
noncomputable def FlocCoeffB (f : CurveFun (F := F)) (a : F) (i : ℕ) : F :=
  if i = 0 then Floc0B f a
  else if i = 1 then Floc1B f a
  else if i = 2 then Floc2B f a
  else 0

/-- `F0 = 0`、`F1 ≠ 0` ⇒ 分支点阶为 `1`。 -/
theorem branch_order_one {f : CurveFun (F := F)} {a : F}
    (h0 : Floc0B f a = 0) (h1 : Floc1B f a ≠ 0) :
    HasseOrder (FlocCoeffB f a) 1 := by
  constructor
  · intro i hi
    interval_cases i
    simpa [FlocCoeffB, h0]
  · simpa [FlocCoeffB, h1]

/-- `F0 = F1 = 0`、`F2 ≠ 0` ⇒ 分支点阶为 `2`。 -/
theorem branch_order_two {f : CurveFun (F := F)} {a : F}
    (h0 : Floc0B f a = 0) (h1 : Floc1B f a = 0) (h2 : Floc2B f a ≠ 0) :
    HasseOrder (FlocCoeffB f a) 2 := by
  constructor
  · intro i hi
    interval_cases i <;> simp [FlocCoeffB, h0, h1]
  · simpa [FlocCoeffB, h2]

end FormalDerivativeRiemann
