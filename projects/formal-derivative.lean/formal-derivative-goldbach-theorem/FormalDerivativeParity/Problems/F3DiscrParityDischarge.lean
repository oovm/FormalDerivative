import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.GroupTheory.Nilpotent
import FormalDerivativeParity.Problems.F3LayerObstruction
import FormalDerivativeParity.Problems.F3DiscrInterface

/-!
# 判别式奇偶接口的无条件实例（$\mathbb F_3$）与 §7.3 障碍的最终形式

`F3LayerObstruction` 把「偶次首一不可约 $\Rightarrow$ 判别式非平方」列为接口
`DiscrParityInterface`。本模块用 `F3DiscrInterface.not_isSquare_discr_of_irreducible`
无条件实例化该接口，并把 §7.3 的三条障碍定理升级为无条件版本：

* `monomial_layer_obstruction_unconditional`：单项式层 $A=T^{3h-1}$ 的任一扰动 $U^3$
  在 $h$ 奇、$3h-1\equiv2\pmod4$ 时使 $P=T^{3h-1}+U^3$ 不可约必假；
* `monomial_layer_no_pair_unconditional`：目标族 $H=T^h-T+1$、初选层 $A=T^{3h-1}$ 时
  不存在扰动使两端同时不可约；
* `no_pair_on_nine_pow_unconditional`：$h=9^t$ 的显式无界族实例。

至此 §7.3 的「判别式障碍」不再依赖任何未形式化接口。
-/

namespace FormalDerivativeParity

open Polynomial

/-- **判别式奇偶接口在 $\mathbb F_3$ 上无条件成立**。 -/
theorem discrParityInterface_f3 : DiscrParityInterface := by
  intro P hmon hirr heven
  exact not_isSquare_discr_of_irreducible hirr hmon heven (by decide)

/-- **单项式层单端障碍（无条件）**。 -/
theorem monomial_layer_obstruction_unconditional
    {h : ℕ} (hh : 0 < h) (hme : Even (3 * h - 1))
    (hodd : Odd ((3 * h - 1) * ((3 * h - 1) - 1) / 2))
    {U : (ZMod 3)[X]} (hU : U.natDegree < h) (hU0 : U.eval 0 = -1) :
    ¬ Irreducible (X ^ (3 * h - 1) + U ^ 3) :=
  monomial_layer_obstruction discrParityInterface_f3 hh hme hodd hU hU0

/-- **单项式层双端障碍（无条件）**。 -/
theorem monomial_layer_no_pair_unconditional
    {h : ℕ} (hh : 0 < h) (hoddh : Odd h)
    (hme : Even (3 * h - 1))
    (hodd : Odd ((3 * h - 1) * ((3 * h - 1) - 1) / 2))
    {U : (ZMod 3)[X]} (hU : U.natDegree < h)
    (hP : Irreducible (X ^ (3 * h - 1) + U ^ 3))
    (hPd : 1 < (X ^ (3 * h - 1) + U ^ 3).natDegree)
    (hQ : Irreducible ((X ^ h - X + 1) ^ 3 - (X ^ (3 * h - 1) + U ^ 3)))
    (hQd : 1 < ((X ^ h - X + 1) ^ 3 - (X ^ (3 * h - 1) + U ^ 3)).natDegree) :
    False :=
  monomial_layer_no_pair discrParityInterface_f3 hh hoddh hme hodd hU hP hPd hQ hQd

/-- **$h=9^t$ 的单项式层双端障碍（无条件）**：目标族 $H=T^{9^t}-T+1$、
初选层 $A=T^{3\cdot9^t-1}$ 中不存在扰动使两端同时不可约。 -/
theorem no_pair_on_nine_pow_unconditional (t : ℕ)
    {U : (ZMod 3)[X]} (hU : U.natDegree < 9 ^ t)
    (hP : Irreducible (X ^ (3 * 9 ^ t - 1) + U ^ 3))
    (hPd : 1 < (X ^ (3 * 9 ^ t - 1) + U ^ 3).natDegree)
    (hQ : Irreducible ((X ^ (9 ^ t) - X + 1) ^ 3 - (X ^ (3 * 9 ^ t - 1) + U ^ 3)))
    (hQd : 1 < ((X ^ (9 ^ t) - X + 1) ^ 3 - (X ^ (3 * 9 ^ t - 1) + U ^ 3)).natDegree) :
    False :=
  no_pair_on_nine_pow discrParityInterface_f3 t hU hP hPd hQ hQd

end FormalDerivativeParity
