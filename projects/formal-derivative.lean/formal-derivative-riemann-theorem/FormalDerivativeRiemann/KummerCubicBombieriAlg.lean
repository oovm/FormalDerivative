import FormalDerivativeRiemann.KummerCubicBombieriBase

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# `y³ = D(x)` 的函数运算与极点阶上界（逻辑块 S8b-2a）

在 `KummerCubicBombieriBase` 的模型 `u = A + yB + y²C` 上加入：

* `add`、`neg`、`smul`、`mul`（按 `y³ = D` 化简的显式公式）；
* `eval_add/neg/smul/mul`：`eval` 在曲线点上是环同态；
* `normPoly_smul`、`normPoly_mul`：范数对纯量乘与乘法兼容；
* `poleOrder_smul_le`、`poleOrder_mul_le`：极点阶的次可加性。

`poleOrder_add_le` 与 Frobenius 扭幂留到下一块（需要分量次数的下界）。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {F : Type*} [Field F]

namespace CFunc3

variable {D : F[X]}

/-- 加法。 -/
noncomputable def add (u v : CFunc3 D) : CFunc3 D :=
  ⟨u.A + v.A, u.B + v.B, u.C + v.C⟩

/-- 取负。 -/
noncomputable def neg (u : CFunc3 D) : CFunc3 D :=
  ⟨-u.A, -u.B, -u.C⟩

/-- 纯量乘法。 -/
noncomputable def smul (c : F) (u : CFunc3 D) : CFunc3 D :=
  ⟨Polynomial.C c * u.A, Polynomial.C c * u.B, Polynomial.C c * u.C⟩

/-- 乘法（按 `y³ = D` 化简）：
`(A + yB + y²C)(A' + yB' + y²C')`
` = (AA' + D(BC' + CB')) + y(AB' + BA' + DCC') + y²(AC' + BB' + CA')`。 -/
noncomputable def mul (u v : CFunc3 D) : CFunc3 D :=
  ⟨u.A * v.A + D * (u.B * v.C + u.C * v.B),
   u.A * v.B + u.B * v.A + D * u.C * v.C,
   u.A * v.C + u.B * v.B + u.C * v.A⟩

@[simp] theorem add_A (u v : CFunc3 D) : (add u v).A = u.A + v.A := rfl

@[simp] theorem add_B (u v : CFunc3 D) : (add u v).B = u.B + v.B := rfl

@[simp] theorem add_C (u v : CFunc3 D) : (add u v).C = u.C + v.C := rfl

@[simp] theorem neg_A (u : CFunc3 D) : (neg u).A = -u.A := rfl

@[simp] theorem neg_B (u : CFunc3 D) : (neg u).B = -u.B := rfl

@[simp] theorem neg_C (u : CFunc3 D) : (neg u).C = -u.C := rfl

@[simp] theorem smul_A (c : F) (u : CFunc3 D) : (smul c u).A = Polynomial.C c * u.A := rfl

@[simp] theorem smul_B (c : F) (u : CFunc3 D) : (smul c u).B = Polynomial.C c * u.B := rfl

@[simp] theorem smul_C (c : F) (u : CFunc3 D) : (smul c u).C = Polynomial.C c * u.C := rfl

@[simp] theorem mul_A (u v : CFunc3 D) :
    (mul u v).A = u.A * v.A + D * (u.B * v.C + u.C * v.B) := rfl

@[simp] theorem mul_B (u v : CFunc3 D) :
    (mul u v).B = u.A * v.B + u.B * v.A + D * u.C * v.C := rfl

@[simp] theorem mul_C (u v : CFunc3 D) :
    (mul u v).C = u.A * v.C + u.B * v.B + u.C * v.A := rfl

/-! ## 求值同态 -/

theorem eval_add (u v : CFunc3 D) (x y : F) :
    eval (add u v) x y = eval u x y + eval v x y := by
  simp only [eval, add, Polynomial.eval_add]
  ring

theorem eval_neg (u : CFunc3 D) (x y : F) :
    eval (neg u) x y = -eval u x y := by
  simp only [eval, neg, Polynomial.eval_neg]
  ring

theorem eval_smul (c : F) (u : CFunc3 D) (x y : F) :
    eval (smul c u) x y = c * eval u x y := by
  simp only [eval, smul, Polynomial.eval_mul, Polynomial.eval_C]
  ring

/-- 求值在曲线点处对乘法同态。 -/
theorem eval_mul (u v : CFunc3 D) (x y : F) (hy : y ^ 3 = D.eval x) :
    eval (mul u v) x y = eval u x y * eval v x y := by
  simp only [eval, mul, Polynomial.eval_add, Polynomial.eval_mul]
  linear_combination -((u.B.eval x * v.C.eval x + u.C.eval x * v.B.eval x
    + y * u.C.eval x * v.C.eval x)) * hy

/-! ## 范数与极点阶 -/

/-- 范数对纯量乘：`Norm(c·u) = c³·Norm(u)`。 -/
theorem normPoly_smul (c : F) (u : CFunc3 D) :
    normPoly (smul c u) = Polynomial.C (c ^ 3) * normPoly u := by
  unfold normPoly smul
  rw [Polynomial.C_pow]
  ring

/-- 范数的乘法性。 -/
theorem normPoly_mul (u v : CFunc3 D) :
    normPoly (mul u v) = normPoly u * normPoly v := by
  unfold normPoly mul
  ring

/-- 极点阶对纯量乘的次可加性。 -/
theorem poleOrder_smul_le (c : F) (u : CFunc3 D) :
    poleOrder (smul c u) ≤ poleOrder u := by
  rw [poleOrder, normPoly_smul, poleOrder]
  exact Polynomial.natDegree_C_mul_le (c ^ 3) (normPoly u)

/-- **极点阶的乘法上界**：`poleOrder(uv) ≤ poleOrder u + poleOrder v`。 -/
theorem poleOrder_mul_le (u v : CFunc3 D) :
    poleOrder (mul u v) ≤ poleOrder u + poleOrder v := by
  rw [poleOrder, normPoly_mul]
  exact Polynomial.natDegree_mul_le

end CFunc3

end FormalDerivativeRiemann
