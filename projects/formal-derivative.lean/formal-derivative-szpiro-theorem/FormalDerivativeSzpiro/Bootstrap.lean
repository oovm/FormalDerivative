import Mathlib.Tactic

/-!
# 六倍界 bootstrap 引擎

纯次数算术：Mason 的三条 max 不等式 `d + 1 ≤ R`、`3a + 1 ≤ R`、`2b + 1 ≤ R`
配合根基分解 `R = a + b + r`，推出 `d ≤ 6r − 6`。

系数和 `1/3 + 1/2 = 5/6 < 1` 是 bootstrap 的来源：幂次 3 与 2 把
`a, b` 两个根基项压回 `R` 的分数倍，余量全部落到 `r` 上。
这是 Szpiro 六倍界的算术核心，不依赖任何函数域机制，
多项式模型与一般函数域实例化都复用本引擎。
-/

namespace FormalDerivative.Szpiro

/-- **六倍界 bootstrap**。

`d` 是余项 `D = A³ − B²` 的次数，`a, b` 是 `A, B` 的根基次数，
`r` 是 `D` 的根基次数，`R = a + b + r` 是 Mason 三项乘积的总根基次数。
结论 `d ≤ 6r − 6` 即六倍界（带 −6 尖锐常数）。 -/
theorem sixfold_bootstrap {d a b r R : ℕ}
    (hR : R = a + b + r) (hd : d + 1 ≤ R) (ha : 3 * a + 1 ≤ R) (hb : 2 * b + 1 ≤ R) :
    d ≤ 6 * r - 6 := by
  have h6a : 6 * a + 2 ≤ 2 * R := by omega
  have h6b : 6 * b + 3 ≤ 3 * R := by omega
  have hsum : 6 * R = 6 * a + 6 * b + 6 * r := by omega
  omega

end FormalDerivative.Szpiro
