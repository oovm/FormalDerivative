/-
Szpiro 猜想研究包，`formal-derivative-fermat-theorem` 的上级包。

数学上是包含关系（Szpiro 六倍界 ⟹ 有效 abc ⟹ 费马大定理），
架构上是上下级依赖：本包复用下级包的除子基础设施与高度界链，
下级包永不依赖本包。所有与费马大定理有关的研究内容留在下级包。

首个里程碑是把 Mordell 曲线 `A^3 - B^2 = D` 的六倍界接到核心包的
Mason 主定理（`Checks/FunctionField.lean` 审计的函数域 abc 链）上。
-/
import FormalDerivativeSzpiro.Bootstrap
import FormalDerivativeSzpiro.MordellSixFold
import FormalDerivativeSzpiro.GeneralField
import FormalDerivativeSzpiro.MordellReduction
