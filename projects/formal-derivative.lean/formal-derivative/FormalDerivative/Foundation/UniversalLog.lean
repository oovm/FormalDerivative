import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# 万有值域

以素数索引上的整数有限支撑函数作为万有加法群，承载任意素数权重的取值：
`ℓ n = Σ_p v_p(n) • ℓ p`。

两类对象需要区分：定义域指数 `v_p(n)` 取值于非负整数；
万有值域允许负系数，因而是整数有限支撑函数，而非非负指数向量。
-/

namespace FormalDerivative

/-- 万有加法群：下标集合 `σ` 上的整数有限支撑函数。 -/
abbrev UniversalValue (σ : Type*) : Type _ := σ →₀ ℤ

/-- 单个素数权重向量：只在 `p` 处取 `w`。 -/
noncomputable def primeWeight {σ : Type*} (p : σ) (w : ℤ) : UniversalValue σ :=
  Finsupp.single p w

end FormalDerivative
