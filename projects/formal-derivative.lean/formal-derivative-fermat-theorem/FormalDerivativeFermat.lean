/-
费马型关系实验包总入口。

分层：

* `Foundations/`  F₁ 基座：Euler 导子、关系稳定性刻画、商导子；
* `FunctionField/`  函数域主线：多项式排除、常数下降、高度界、S-单位、
  Davenport–Stothers、广义费马与 Catalan 对照；
* `Counterexamples/`  反例与边界：特征 p、其他域、有理函数域、纯不可分、有限域；
* `Integer/`  整数侧：权重 abc、radical 成本实验、3-adic 递进；
* `Curves/`  费马曲线：坐标环、不可约性、三次除子链、五次下降；
* `NumberField/`  数域单位与高度；
* `Problem/`  问题陈述与规范化；`Diagnostics/`  诊断；`Checks/`  审计。

与费马大定理有关的研究全部在本包；Szpiro 主线在
`formal-derivative-szpiro-theorem` 包。
-/
import FormalDerivativeFermat.Foundations.EulerRelation
import FormalDerivativeFermat.Foundations.StabilityCharacterization
import FormalDerivativeFermat.Foundations.FermatQuotient
import FormalDerivativeFermat.FunctionField.PolynomialFermat
import FormalDerivativeFermat.FunctionField.FractionDerivation
import FormalDerivativeFermat.FunctionField.ConstantDescent
import FormalDerivativeFermat.FunctionField.LogDerivative
import FormalDerivativeFermat.FunctionField.LogDerivativeExclusion
import FormalDerivativeFermat.FunctionField.SizeBudget
import FormalDerivativeFermat.FunctionField.FermatAbcHeight
import FormalDerivativeFermat.FunctionField.FermatAbcConsequences
import FormalDerivativeFermat.FunctionField.SUnitHeight
import FormalDerivativeFermat.FunctionField.PowerSumHeight
import FormalDerivativeFermat.FunctionField.GeneralizedThreeTermHeight
import FormalDerivativeFermat.FunctionField.DavenportStothers
import FormalDerivativeFermat.FunctionField.CatalanFunctionField
import FormalDerivativeFermat.FunctionField.GeneralizedFermat
import FormalDerivativeFermat.FunctionField.RiemannHurwitzP1
import FormalDerivativeFermat.Counterexamples.CharPCounterexample
import FormalDerivativeFermat.Counterexamples.OtherFields
import FormalDerivativeFermat.Counterexamples.RationalFunction
import FormalDerivativeFermat.Counterexamples.Inseparable
import FormalDerivativeFermat.Counterexamples.FiniteField
import FormalDerivativeFermat.Integer.IntegerBudget
import FormalDerivativeFermat.Integer.WeightedLog
import FormalDerivativeFermat.Integer.SmallWeight
import FormalDerivativeFermat.Integer.SmallRadicalCost
import FormalDerivativeFermat.Integer.OnePlusPowerCost
import FormalDerivativeFermat.Integer.TameWeightExclusion
import FormalDerivativeFermat.Integer.DeltaObstruction
import FormalDerivativeFermat.Integer.Unified
import FormalDerivativeFermat.Curves.FermatCurveField
import FormalDerivativeFermat.Curves.FermatCurveIrreducible
import FormalDerivativeFermat.Curves.FermatCurveFunctionField
import FormalDerivativeFermat.Curves.FermatCurveDerivation
import FormalDerivativeFermat.Curves.FermatCubicPoints
import FormalDerivativeFermat.Curves.FermatCubicDivisor
import FormalDerivativeFermat.Curves.FermatCubicLocalization
import FormalDerivativeFermat.Curves.FermatCubicDivisorOrder
import FormalDerivativeFermat.Curves.FifthPowerDescent
import FormalDerivativeFermat.NumberField.NumberFieldFermat
import FormalDerivativeFermat.NumberField.NumberFieldLogDefect
import FormalDerivativeFermat.NumberField.NumberFieldHeight
import FormalDerivativeFermat.Problem.Statements
import FormalDerivativeFermat.Problem.Normalization
import FormalDerivativeFermat.Diagnostics.RelationImage
