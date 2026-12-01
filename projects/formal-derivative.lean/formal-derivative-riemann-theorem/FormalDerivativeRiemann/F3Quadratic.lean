import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# 𝔽₃ 上的二次特征与模 `T³ - T` 的抵消核

本文件是 [10 计划](../../../../规划设计/formal-derivative/10-RH从有限域二次特征起步.md)
中 `𝔽₃[T]` 例子“加法给出抵消”一步的第一层实现。

* `eta3` 是 `𝔽₃` 上的二次特征：`η(0)=0`、`η(1)=1`、`η(2)=-1`；
  `eta3_sum` 证明全体元素上的特征和为 `0`。
* `quadChar f = η(f(0)) η(f(1)) η(f(−1))` 是模 `T³ - T` 的特征；
  `modulus3_eval_*` 与 `quadChar_mul_modulus_add` 说明它只依赖 `f` 在模
  `T³ - T` 下的余式。
* `sum_quadChar_remain`：在所有次数 `< 3` 的余式上特征和为 `0`。这是
  “余类等频、特征总和为零”的可检验版本。

边界：本文件只处理特征与单个余式层；次数 `n ≥ 3` 的首一多项式求和（`L(u)` 的
整体抵消）、`uL'/L` 的两项读数、`L(u)=1+3u²` 与临界线结论仍待下一逻辑块。
-/

namespace FormalDerivativeRiemann

open Finset Polynomial

/-- `𝔽₃` 上的二次特征：`0 ↦ 0`、`1 ↦ 1`、`2 ↦ -1`。 -/
noncomputable def eta3 (x : ZMod 3) : ℂ :=
  if x = 0 then 0 else if x = 1 then 1 else -1

/-- `η(0) = 0`。 -/
@[simp] theorem eta3_zero : eta3 0 = 0 := by
  unfold eta3
  rw [if_pos rfl]

/-- `η(1) = 1`。 -/
@[simp] theorem eta3_one : eta3 1 = 1 := by
  unfold eta3
  rw [if_neg (by decide), if_pos rfl]

/-- `η(2) = -1`，因为 `2` 是 `𝔽₃` 中的非平方元。 -/
@[simp] theorem eta3_two : eta3 2 = -1 := by
  unfold eta3
  rw [if_neg (by decide), if_neg (by decide)]

/-- 二次特征在 `𝔽₃` 全体元素上的和为 `0`。 -/
theorem eta3_sum : ∑ x : ZMod 3, eta3 x = 0 := by
  rw [show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    eta3_zero, eta3_one, eta3_two]
  norm_num

/-- 三个独立变量的特征乘积之和为零：`(Σ η)³ = 0`。 -/
theorem sum_eta3_prod :
    ∑ p : ZMod 3 × ZMod 3 × ZMod 3, eta3 p.1 * eta3 p.2.1 * eta3 p.2.2 = 0 := by
  have hq : ∑ q : ZMod 3 × ZMod 3, eta3 q.1 * eta3 q.2 = 0 := by
    rw [Fintype.sum_prod_type]
    simp only [Prod.fst, Prod.snd]
    rw [← Finset.sum_mul_sum]
    simp [eta3_sum]
  have h1 : ∑ a : ZMod 3, ∑ q : ZMod 3 × ZMod 3, eta3 a * (eta3 q.1 * eta3 q.2) = 0 := by
    rw [← Finset.sum_mul_sum, eta3_sum, hq, zero_mul]
  rw [Fintype.sum_prod_type]
  simpa [mul_assoc] using h1

/-- 模 `T³ - T`，它在 `0, 1, -1` 三点取值均为零。 -/
noncomputable def modulus3 : (ZMod 3)[X] :=
  X ^ 3 - X

/-- `(T³ - T)(0) = 0`。 -/
@[simp] theorem modulus3_eval_zero : modulus3.eval 0 = 0 := by
  simp [modulus3]

/-- `(T³ - T)(1) = 0`。 -/
@[simp] theorem modulus3_eval_one : modulus3.eval 1 = 0 := by
  simp [modulus3]

/-- `(T³ - T)(2) = 0`，其中 `2 = -1`。 -/
@[simp] theorem modulus3_eval_two : modulus3.eval 2 = 0 := by
  simp [modulus3]

/-- 模 `T³ - T` 的二次特征：`f ↦ η(f(0)) η(f(1)) η(f(2))`。 -/
noncomputable def quadChar (f : (ZMod 3)[X]) : ℂ :=
  eta3 (f.eval 0) * eta3 (f.eval 1) * eta3 (f.eval 2)

/-- 特征只依赖模 `T³ - T` 的余式。 -/
theorem quadChar_mul_modulus_add (g r : (ZMod 3)[X]) :
    quadChar (modulus3 * g + r) = quadChar r := by
  unfold quadChar
  simp only [eval_add, eval_mul]
  rw [modulus3_eval_zero, modulus3_eval_one, modulus3_eval_two]
  simp

/-- 次数 `< 3` 的余式，按三个系数参数化。 -/
noncomputable def remain (p : ZMod 3 × ZMod 3 × ZMod 3) : (ZMod 3)[X] :=
  C p.1 + C p.2.1 * X + C p.2.2 * X ^ 2

/-- 系数三元组到三点取值三元组的可逆线性变换：
`(a,b,c) ↦ (a, a+b+c, a+2b+c)`。 -/
noncomputable def valueEquiv : ZMod 3 × ZMod 3 × ZMod 3 ≃ ZMod 3 × ZMod 3 × ZMod 3 where
  toFun p := (p.1, p.1 + p.2.1 + p.2.2, p.1 + 2 * p.2.1 + p.2.2)
  invFun q := (q.1, q.2.2 - q.2.1, 2 * q.2.1 - q.1 - q.2.2)
  left_inv := by
    intro p
    ext <;> simp <;> ring
  right_inv := by
    intro q
    ext <;> simp <;> ring

/-- 余式的特征等于其在 `0, 1, 2` 三点取值上的特征乘积。 -/
theorem quadChar_remain (p : ZMod 3 × ZMod 3 × ZMod 3) :
    quadChar (remain p) =
      eta3 p.1 * eta3 (p.1 + p.2.1 + p.2.2) * eta3 (p.1 + 2 * p.2.1 + p.2.2) := by
  unfold quadChar remain
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, mul_zero, add_zero, mul_one,
    one_pow, zero_pow (by decide : 2 ≠ 0)]
  have h2 : p.1 + p.2.1 * (2 : ZMod 3) + p.2.2 * (2 : ZMod 3) ^ 2
      = p.1 + 2 * p.2.1 + p.2.2 := by
    rw [show ((2 : ZMod 3) ^ 2) = 1 by decide]
    ring
  rw [h2]

/-- 全部次数 `< 3` 的余式上，特征和为零。 -/
theorem sum_quadChar_remain :
    ∑ p : ZMod 3 × ZMod 3 × ZMod 3, quadChar (remain p) = 0 := by
  calc
    ∑ p : ZMod 3 × ZMod 3 × ZMod 3, quadChar (remain p)
        = ∑ p : ZMod 3 × ZMod 3 × ZMod 3,
            (fun q => eta3 q.1 * eta3 q.2.1 * eta3 q.2.2) (valueEquiv p) := by
          apply Finset.sum_congr rfl
          intro p _
          rw [quadChar_remain]
          simp [valueEquiv]
    _ = ∑ q : ZMod 3 × ZMod 3 × ZMod 3, eta3 q.1 * eta3 q.2.1 * eta3 q.2.2 :=
          Fintype.sum_equiv valueEquiv _ _ (fun p => rfl)
    _ = 0 := sum_eta3_prod

end FormalDerivativeRiemann
