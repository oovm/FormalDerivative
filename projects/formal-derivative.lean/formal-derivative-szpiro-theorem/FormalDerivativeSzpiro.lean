/-
Szpiro 猜想研究包，`formal-derivative-fermat-theorem` 的上级包。

函数域的六倍界、数域的极小判别式界与有效 abc 分别验收。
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
import FormalDerivativeSzpiro.HeightBounds
import FormalDerivativeSzpiro.MordellReduction
import FormalDerivativeSzpiro.IntegralLift
import FormalDerivativeSzpiro.Elliptic
import FormalDerivativeSzpiro.FibreComparison
import FormalDerivativeSzpiro.GlobalExcess
import FormalDerivativeSzpiro.SpecialFibre
import FormalDerivativeSzpiro.Seventh
import FormalDerivativeSzpiro.CubeGap
import FormalDerivativeSzpiro.FreyPowers
import FormalDerivativeSzpiro.FirstOrder
import FormalDerivativeSzpiro.LiftLoss
import FormalDerivativeSzpiro.FreyThreshold
import FormalDerivativeSzpiro.BaseThreshold
import FormalDerivativeSzpiro.ClassSupport
import FormalDerivativeSzpiro.FieldProfile
import FormalDerivativeSzpiro.FieldTwist
import FormalDerivativeSzpiro.FieldExcess
import FormalDerivativeSzpiro.FieldBound
import FormalDerivativeSzpiro.FieldNorm
import FormalDerivativeSzpiro.QuinticPowers
