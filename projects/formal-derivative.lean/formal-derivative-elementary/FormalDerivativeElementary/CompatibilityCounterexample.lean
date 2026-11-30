import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Ideal.Basic

import FormalDerivative

/-!
# 配平与稳定性的反例

在 `ℚ[x₂, x₃, x₅]` 与关系理想 `J = (x₂ + x₃ - x₅)` 上取权重 `(1, 6, 4)`：

- 数值配平成立：`2 + 18 - 20 = 0`；
- 导后的关系像为 `x₂ + 6 x₃ - 4 x₅`，模 `J` 为 `-3 x₂ + 2 x₃`，不落在 `J` 内。

非成员性由满足原关系、但不满足导后关系的具体赋值证明。
-/

namespace FormalDerivativeElementary

open MvPolynomial

/-- 三个变量分别对应 `x₂, x₃, x₅`。 -/
abbrev Var3 := Fin 3

/-- 权重向量 `(1, 6, 4)`。 -/
def exampleWeight : Var3 → ℚ := ![1, 6, 4]

/-- 关系多项式 `x₂ + x₃ - x₅`。 -/
noncomputable def relationPoly : MvPolynomial Var3 ℚ :=
  X 0 + X 1 - X 2

/-- 由权重定义的导子：在变量上取 `∂ x_i = w_i x_i`。 -/
noncomputable def exampleDerivation :
    Derivation ℚ (MvPolynomial Var3 ℚ) (MvPolynomial Var3 ℚ) :=
  MvPolynomial.mkDerivation ℚ fun i => C (exampleWeight i) * X i

/-- 导子在关系多项式上的取值。 -/
theorem exampleDerivation_relation :
    exampleDerivation relationPoly =
      C 1 * X 0 + C 6 * X 1 - C 4 * X 2 := by
  simp [exampleDerivation, relationPoly, exampleWeight, MvPolynomial.mkDerivation_X]

/-- 求值点 `x₂ = 1, x₃ = 0, x₅ = 1`，它满足关系 `x₂ + x₃ = x₅`。 -/
def evalPoint : Var3 → ℚ := ![1, 0, 1]

/-- 关系多项式在求值点处为零。 -/
theorem eval_relationPoly : MvPolynomial.eval evalPoint relationPoly = 0 := by
  simp [relationPoly, evalPoint]

/-- 导后的关系在求值点处等于 `-3`，因而不能属于关系理想。 -/
theorem eval_derivation_relation :
    MvPolynomial.eval evalPoint (exampleDerivation relationPoly) = -3 := by
  rw [exampleDerivation_relation]
  simp [evalPoint]
  norm_num

/-- 导后的关系多项式不在由 `relationPoly` 生成的主理想内。

若它属于主理想，则它等于 `relationPoly` 的某个倍数；在满足关系的求值点处，
后者必为零，与导后取值为 `-3` 矛盾。 -/
theorem derivation_relation_not_mem_span :
    exampleDerivation relationPoly ∉ Ideal.span ({relationPoly} :
      Set (MvPolynomial Var3 ℚ)) := by
  intro hmem
  rw [Ideal.mem_span_singleton] at hmem
  obtain ⟨q, hq⟩ := hmem
  have h := congrArg (MvPolynomial.eval evalPoint) hq
  rw [map_mul, eval_relationPoly, zero_mul, eval_derivation_relation] at h
  norm_num at h

/-- 数值配平本身成立：`2 · 1 + 3 · 6 - 5 · 4 = 0`。 -/
theorem numerical_balance : 2 * (1 : ℚ) + 3 * 6 - 5 * 4 = 0 := by
  norm_num

end FormalDerivativeElementary
