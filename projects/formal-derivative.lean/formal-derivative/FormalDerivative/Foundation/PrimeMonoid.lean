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

/-- 素数索引集合，用作万有值域的下标类型。 -/
abbrev PrimeIndex : Type := { p : ℕ // p.Prime }

end FormalDerivative
