/-
根模块：奇偶屏障实验包，单向依赖核心包 `formalDerivative`。

模块按层组织：`Grading` 与 `Families` 建立分级和有限样本，
`Sieve` 给出观测反例，`Estimates` 记录素数与半素数的有限传递，
`Problems` 接入固定和、固定差与多坐标实例。
-/
import FormalDerivativeParity.Grading.Graded
import FormalDerivativeParity.Grading.Omega
import FormalDerivativeParity.Families.Finite
import FormalDerivativeParity.Families.GradedPair
import FormalDerivativeParity.Grading.Profile
import FormalDerivativeParity.Grading.PolynomialOmega
import FormalDerivativeParity.Sieve.LocalData
import FormalDerivativeParity.Sieve.Indistinguishable
import FormalDerivativeParity.Estimates.PrimeAlmostPrime
import FormalDerivativeParity.Estimates.PrimeIntervalGrading
import FormalDerivativeParity.Estimates.BalancedSemiprime
import FormalDerivativeParity.Problems.Goldbach
import FormalDerivativeParity.Problems.TwinPrimes
import FormalDerivativeParity.Problems.AdmissibleTuples
import FormalDerivativeParity.Problems.PolynomialQuadratic
import FormalDerivativeParity.Problems.PolynomialExample
import FormalDerivativeParity.Problems.PolynomialFrobenius
import FormalDerivativeParity.Problems.PolynomialGoldbach
