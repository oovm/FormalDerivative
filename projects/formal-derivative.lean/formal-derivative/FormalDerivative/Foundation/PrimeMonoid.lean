import Mathlib.Algebra.Group.Monoid
import Mathlib.Data.Nat.Prime.Basic

/-!
# 正整数乘法模型与素数索引

定义域取正整数，吸收元 `0` 不在其中；万有值域的下标集合取素数。

正整数与其素因子指数向量的对应由唯一分解给出，指数向量以素数索引的
整数有限支撑函数表示，见 `UniversalLog`。
-/

namespace FormalDerivative

/-- 正整数乘法模型的定义域：非零自然数。 -/
abbrev NatPos : Type := { n : ℕ // n ≠ 0 }

/-- 正整数在乘法下构成交换幺半群；吸收元 `0` 不在载体中。 -/
instance : CommMonoid NatPos where
  mul a b := ⟨a.1 * b.1, Nat.mul_ne_zero a.2 b.2⟩
  one := ⟨1, by decide⟩
  mul_assoc a b c := by ext; exact Nat.mul_assoc a.1 b.1 c.1
  mul_comm a b := by ext; exact Nat.mul_comm a.1 b.1
  one_mul a := by ext; exact one_mul a.1
  mul_one a := by ext; exact mul_one a.1

/-- 素数索引集合，用作万有值域的下标类型。 -/
abbrev PrimeIndex : Type := { p : ℕ // p.Prime }

end FormalDerivative
