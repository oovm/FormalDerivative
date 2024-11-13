import FormalDerivativeRiemann.StepanovInfra
import FormalDerivativeRiemann.FiberBridge
import Mathlib.Algebra.Polynomial.HasseDeriv

/-!
# 非分支点的 Hasse 局部读数

对 `E: y² = M(x)`、`M = X(X-1)(X-2)`，取非分支点 `P=(a,b)`：
`b ≠ 0`、`b² = M(a)`。局部参数为 `u = x - a`。

本文件定义 `y` 的前两阶 Hasse 系数 `y1, y2`，证明

* `2b y1 = M^{[1]}(a)`；
* `2b y2 + y1² = M^{[2]}(a)`；

并对 `F = A(x) + yB(x)` 定义局部系数 `F0, F1, F2`，证明

* `F0 = 0`、`F1 ≠ 0` ⇒ 阶为 `1`；
* `F0 = F1 = 0`、`F2 ≠ 0` ⇒ 阶为 `2`。

这里的“阶”由截断 Hasse 数据 `HasseOrder` 定义；尚未接入完整函数域的
局部环或离散赋值。`M'(a)` 的可逆性作为假设 `hcoeff M a 1 ≠ 0` 保留：
非分支点本身只保证 `2b ≠ 0`，`M'(a)` 可以在非根点取零。
-/

namespace FormalDerivativeRiemann

open Polynomial

variable {F : Type*} [Field F] [CharP F 5]

/-- 多项式 `p` 在 `a` 的第 `i` 个 Hasse 系数。 -/
noncomputable def hcoeff (p : F[X]) (a : F) (i : ℕ) : F :=
  (hasseDeriv i p).eval a

/-- `y` 在非分支点的一阶 Hasse 系数。 -/
noncomputable def y1 (a b : F) : F :=
  hcoeff (M2P (F := F)) a 1 / (2 * b)

/-- `y` 在非分支点的二阶 Hasse 系数。 -/
noncomputable def y2 (a b : F) : F :=
  (hcoeff (M2P (F := F)) a 2 - (y1 (F := F) a b) ^ 2) / (2 * b)

/-- 特征 `5` 中 `2 ≠ 0`。 -/
theorem two_ne_zero_hasse : (2 : F) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : F) = 0 := h
  rw [CharP.cast_eq_zero_iff F 5 2] at h'
  norm_num at h'

/-- 特征 `5` 中 `2b ≠ 0`（当 `b ≠ 0`）。 -/
theorem two_mul_b_ne_zero {b : F} (hb : b ≠ 0) : (2 : F) * b ≠ 0 :=
  mul_ne_zero two_ne_zero_hasse hb

/-- `2b` 可逆。 -/
theorem two_mul_b_isUnit {b : F} (hb : b ≠ 0) : IsUnit ((2 : F) * b) :=
  isUnit_iff_ne_zero.mpr (two_mul_b_ne_zero hb)

/-- `M^{[1]}(a)` 可逆（当它非零）。 -/
theorem M_hasse_one_isUnit {a : F}
    (h : hcoeff (M2P (F := F)) a 1 ≠ 0) :
    IsUnit (hcoeff (M2P (F := F)) a 1) :=
  isUnit_iff_ne_zero.mpr h

/-- `2b y1 = M^{[1]}(a)`。 -/
theorem y1_spec {a b : F} (hb : b ≠ 0) :
    (2 : F) * b * y1 (F := F) a b = hcoeff (M2P (F := F)) a 1 := by
  unfold y1
  field_simp [two_mul_b_ne_zero hb, two_ne_zero_hasse]

/-- `2b y2 + y1² = M^{[2]}(a)`。 -/
theorem y2_spec {a b : F} (hb : b ≠ 0) :
    (2 : F) * b * y2 (F := F) a b + (y1 (F := F) a b) ^ 2 =
      hcoeff (M2P (F := F)) a 2 := by
  unfold y2
  field_simp [two_mul_b_ne_zero hb, two_ne_zero_hasse]
  ring

/-- `F` 的零阶局部系数。 -/
noncomputable def Floc0 (f : CurveFun (F := F)) (a b : F) : F :=
  f.a.eval a + b * f.b.eval a

/-- `F` 的一阶局部系数。 -/
noncomputable def Floc1 (f : CurveFun (F := F)) (a b : F) : F :=
  hcoeff f.a a 1 + y1 (F := F) a b * f.b.eval a + b * hcoeff f.b a 1

/-- `F` 的二阶局部系数。 -/
noncomputable def Floc2 (f : CurveFun (F := F)) (a b : F) : F :=
  hcoeff f.a a 2 + b * hcoeff f.b a 2 +
    y1 (F := F) a b * hcoeff f.b a 1 + y2 (F := F) a b * f.b.eval a

/-- `Floc0` 就是逐点取值。 -/
theorem Floc0_eq_evalAt (f : CurveFun (F := F)) (a b : F) :
    Floc0 f a b = f.evalAt a b := rfl

/-- 截断 Hasse 数据的阶：前 `r` 项为零，第 `r` 项非零。 -/
def HasseOrder (c : ℕ → F) (r : ℕ) : Prop :=
  (∀ i < r, c i = 0) ∧ c r ≠ 0

/-- `F` 的截断局部系数序列。 -/
noncomputable def FlocCoeff (f : CurveFun (F := F)) (a b : F) (i : ℕ) : F :=
  if i = 0 then Floc0 f a b
  else if i = 1 then Floc1 f a b
  else if i = 2 then Floc2 f a b
  else 0

/-- `F0 = 0`、`F1 ≠ 0` ⇒ 非分支点阶为 `1`。 -/
theorem order_one_of_Floc0_Floc1 {f : CurveFun (F := F)} {a b : F}
    (h0 : Floc0 f a b = 0) (h1 : Floc1 f a b ≠ 0) :
    HasseOrder (FlocCoeff f a b) 1 := by
  constructor
  · intro i hi
    interval_cases i
    simpa [FlocCoeff, h0]
  · simpa [FlocCoeff, h1]

/-- `F0 = F1 = 0`、`F2 ≠ 0` ⇒ 非分支点阶为 `2`。 -/
theorem order_two_of_Floc0_Floc1_Floc2 {f : CurveFun (F := F)} {a b : F}
    (h0 : Floc0 f a b = 0) (h1 : Floc1 f a b = 0) (h2 : Floc2 f a b ≠ 0) :
    HasseOrder (FlocCoeff f a b) 2 := by
  constructor
  · intro i hi
    interval_cases i <;> simp [FlocCoeff, h0, h1]
  · simpa [FlocCoeff, h2]

end FormalDerivativeRiemann
