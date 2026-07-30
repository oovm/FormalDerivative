/-
Szpiro 猜想研究包，`formal-derivative-fermat-theorem` 的上级包。

数学上是包含关系（Szpiro 六倍界 ⟹ 有效 abc ⟹ 费马大定理），
架构上本包是上级理论包：只依赖核心包，永不依赖下级包
`formal-derivative-fermat-theorem`；下级包可引入本包结论推导
费马特例与衍生结论。费马大定理研究内容留在下级包。

首个里程碑是把 Mordell 曲线 `A^3 - B^2 = D` 的六倍界接到核心包的
Mason 主定理（`Checks/FunctionField.lean` 审计的函数域 abc 链）上。
-/
import FormalDerivativeSzpiro.Bootstrap
import FormalDerivativeSzpiro.MordellSixFold
import FormalDerivativeSzpiro.GeneralField
import FormalDerivativeSzpiro.Multiplicity
import FormalDerivativeSzpiro.WronskianLocal
import FormalDerivativeSzpiro.Conductorized
import FormalDerivativeSzpiro.MordellReduction
