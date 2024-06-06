import FormalDerivativeFermat.Problem.Statements
import FormalDerivative.Instances.ArithmeticDerivative

/-!
# 整数侧条件性费马排除：给定权重预算

本文件把整数侧已有的条件性定量链接到费马三元组。取

`a = x^n`，`b = y^n`，`c = z^n`，`x^n + y^n = z^n`，

并显式保留三项假设：

* 一阶配平：`D_w(z^n) = D_w(x^n) + D_w(y^n)`；
* Wronskian 非零：`x^n · D_w(y^n) − y^n · D_w(x^n) ≠ 0`；
* 尺寸预算：`rad(x^n y^n z^n) · (M(x^n) + M(y^n)) < z^n`。

在这些假设下，`abc_le_radical_mul_weightedLogSize` 与预算直接冲突，故无解。

这不是整数费马大定理的证明。它只把当前形式导子路线所缺的桥精确写成
一个可检验的尺寸预算：去掉最后一条，剩下的正是函数域证明里由
Wronskian 与次数界承担的全局估计；整数侧尚未证明该估计。
-/

namespace FormalDerivative

open UniqueFactorizationMonoid

/-- 条件性整数费马排除：在配平、Wronskian 非零与尺寸预算下，
`x^n + y^n = z^n` 没有正整数解。 -/
theorem no_fermat_of_weighted_size_budget (w : ℕ → ℤ) {x y z n : ℕ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hcop_xy : x.Coprime y) (hcop_yz : y.Coprime z)
    (hF : x ^ n + y ^ n = z ^ n)
    (hbal : weightedArithmeticDerivative w ⟨z ^ n, pow_ne_zero n hz⟩ =
      weightedArithmeticDerivative w ⟨x ^ n, pow_ne_zero n hx⟩ +
        weightedArithmeticDerivative w ⟨y ^ n, pow_ne_zero n hy⟩)
    (hW : (x ^ n : ℤ) * weightedArithmeticDerivative w ⟨y ^ n, pow_ne_zero n hy⟩ -
        (y ^ n : ℤ) * weightedArithmeticDerivative w ⟨x ^ n, pow_ne_zero n hx⟩ ≠ 0)
    (hbudget : radical (x ^ n * y ^ n * z ^ n) *
        (weightedLogSize w (x ^ n) + weightedLogSize w (y ^ n)) < z ^ n) :
    False := by
  have hab : (x ^ n).Coprime (y ^ n) := hcop_xy.pow n n
  have hbc : (y ^ n).Coprime (z ^ n) := hcop_yz.pow n n
  have hchain := abc_le_radical_mul_weightedLogSize (w := w)
    (a := (⟨x ^ n, pow_ne_zero n hx⟩ : NatPos))
    (b := (⟨y ^ n, pow_ne_zero n hy⟩ : NatPos))
    (c := (⟨z ^ n, pow_ne_zero n hz⟩ : NatPos)) hab hbc hF.symm hbal hW
  have hchain' : z ^ n ≤ radical (x ^ n * y ^ n * z ^ n) *
      (weightedLogSize w (x ^ n) + weightedLogSize w (y ^ n)) := by
    simpa using hchain
  omega

end FormalDerivative
