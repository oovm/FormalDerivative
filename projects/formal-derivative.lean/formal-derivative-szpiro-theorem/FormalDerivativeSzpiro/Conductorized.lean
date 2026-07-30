import FormalDerivative.Algebra.FunctionFieldConductorizedUnconditional
import FormalDerivativeSzpiro.GeneralField

/-!
# 导体口径的 Szpiro 骨干（一般函数域）

把骨干不等式 `szpiro_backbone` 中的亏格项 `2g−2` 升级为
**导体校正不同除子**的次数：核心包的无条件 conductor 校正 Mason
`mason_conductorized_full_general_unconditional` 给出

`−deg(𝔇_enl(cond) + E∞(cond')) ≤ minOrd + spread`，

与逐点极点控制 `poleDegree_le_neg_minOrder`（无公共零点假设）拼接后得

`poleDeg w ≤ rU + rV + rW + deg(𝔇_enl(cond) + E∞(cond'))`。

右侧的除子次数完全由 Kähler 零化子（conductor）与整闭包不同
决定——这正是蓝图第 3 条要求的「极小判别式除子口径」：
仿射次数界 `2g−2` 被替换为可逐位计算的导体校正量，
一般亏格与分歧的代价全部显式进入常数侧。
-/

namespace FormalDerivative.Szpiro

open scoped Polynomial RatFunc nonZeroDivisors IntermediateField.algebraAdjoinAdjoin
open Polynomial FunctionField

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

noncomputable section

/-- **导体口径 Szpiro 骨干**：Mordell 三元组 `(u³, −v², w)` 的极点次数
不超过三根基次数加导体校正不同除子次数。 -/
theorem szpiro_backbone_conductorized
    (θ cond : ringOfIntegers F K) (hcond0 : cond ≠ 0)
    (θ' cond' : InfinityIntegers F K) (hcond0' : cond' ≠ 0)
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    {u v w : K} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hrel : u ^ 3 - v ^ 2 = w)
    (hW0 : w * D (u ^ 3) - u ^ 3 * D w ≠ 0)
    (hcop : ∀ P, ¬(0 < trueDivisorFinsupp F K u P ∧ 0 < trueDivisorFinsupp F K v P)) :
    poleDegree F K w ≤
      radicalDegree F K u + radicalDegree F K v + radicalDegree F K w +
        fullDivisorDegree F K (enlargedDifferentDivisor F K θ cond hcond0 +
          (infinityEinftyConductorized F K θ' cond' hcond0').embDomain
            Function.Embedding.inr) := by
  have h1 := poleDegree_le_neg_minOrder F K hu hv hw hrel hcop
  have h2 := mason_conductorized_full_general_unconditional F K θ cond hcond0
    θ' cond' hcond0' D hD hDmap
    (pow_ne_zero 3 hu) (neg_ne_zero.mpr (pow_ne_zero 2 hv)) hw
    ((sub_eq_add_neg (u ^ 3 : K) (v ^ 2)).symm.trans hrel) rfl hW0
  have h3 := spreadSupportDegree_le_radical_triple F K (u ^ 3) (-v ^ 2) w
  have h4 : radicalDegree F K (u ^ 3) = radicalDegree F K u :=
    radicalDegree_pow F K hu (by decide)
  have h5 : radicalDegree F K (-v ^ 2) = radicalDegree F K v := by
    rw [radicalDegree_neg F K (pow_ne_zero 2 hv), radicalDegree_pow F K hv (by decide)]
  linarith

end

end FormalDerivative.Szpiro
