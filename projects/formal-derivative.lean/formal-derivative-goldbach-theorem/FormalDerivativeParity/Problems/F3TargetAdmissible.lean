import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.Nilpotent
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import FormalDerivativeParity.Problems.F3TargetLayerNecessary
import FormalDerivativeParity.Problems.F3TargetSquarefree

/-!
# 目标层双不可约的准入条件组

把目标层的两条机器化结论合成一条搜索准入规则。设 $H=TJ+a$、$P=T^2J^3+U^3$、
$Q=H^3-P$，$h$ 奇、$m=3h-1\equiv2\pmod4$、$J$ 首一 $\deg J=h-1$、$\deg U<h$、
$U(0)=-1$。若 $P$ 与 $Q$ 都不可约，则

1. $\operatorname{Res}(U,J)=2$（判别式奇偶接口，`target_layer_resultant_eq_two_of_irreducible`）；
2. $U(0)\ne0$ 且 $a-U(0)\ne0$；
3. $U$ 与 $J$ 互素，$H-U$ 与 $J$ 互素（平方自由判据）。

即任何候选 $U$ 必须同时通过「剩余式 $=2$」与「双平方自由」两关。
-/

namespace FormalDerivativeParity

open Polynomial

/-- **目标层双不可约的准入条件组**。 -/
theorem target_layer_double_irreducible_necessary {h : ℕ} (hh : 0 < h) (hodd : Odd h)
    (hme : Even (3 * h - 1))
    (hoddm : Odd ((3 * h - 1) * ((3 * h - 1) - 1) / 2))
    {J U : (ZMod 3)[X]} {a : ZMod 3} (hJ : J.Monic) (hJdeg : J.natDegree = h - 1)
    (hU : U.natDegree < h) (hU0 : U.eval 0 = -1)
    (hP : Irreducible (X ^ 2 * J ^ 3 + U ^ 3))
    (hQ : Irreducible ((X * J + C a) ^ 3 - (X ^ 2 * J ^ 3 + U ^ 3))) :
    Polynomial.resultant U J U.natDegree (h - 1) = 2 ∧
      U.eval 0 ≠ 0 ∧ a - U.eval 0 ≠ 0 ∧
      IsCoprime U J ∧ IsCoprime (X * J + C a - U) J := by
  have hres : Polynomial.resultant U J U.natDegree (h - 1) = 2 :=
    target_layer_resultant_eq_two_of_irreducible hh hodd hme hoddm hJ hJdeg hU hU0 hP
  have hsqP : Squarefree (X ^ 2 * J ^ 3 + U ^ 3) := hP.squarefree
  have hsqQ : Squarefree ((X * J + C a) ^ 3 - (X ^ 2 * J ^ 3 + U ^ 3)) := hQ.squarefree
  obtain ⟨h1, h2, h3, h4⟩ :=
    (target_layer_squarefree_pair_iff (J := J) (U := U) (a := a)).mp ⟨hsqP, hsqQ⟩
  exact ⟨hres, h1, h2, h3, h4⟩

end FormalDerivativeParity
