/-
Szpiro 猜想研究包。

所有与费马大定理有关的研究保留在 `formal-derivative-fermat-theorem` 包，
本包只承载 Szpiro 主线。首个里程碑是把 Mordell 曲线 `A^3 - B^2 = D` 的
六倍界接到核心包的 Mason 主定理（`Checks/FunctionField.lean` 审计的
函数域 abc 链）上。
-/
import FormalDerivativeSzpiro.Bootstrap
import FormalDerivativeSzpiro.MordellSixFold
import FormalDerivativeSzpiro.GeneralField
import FormalDerivativeSzpiro.MordellReduction
