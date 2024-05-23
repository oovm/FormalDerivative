/-
根模块：奇偶屏障实验包，单向依赖核心包 `formalDerivative`。

模块按层组织：`Grading` 与 `Families` 建立分级和有限样本，
后续层在此之上接入观测、估计与具体问题。
-/
import FormalDerivativeParity.Grading.Omega
import FormalDerivativeParity.Families.Finite
import FormalDerivativeParity.Grading.Profile
