import FormalDerivative.Algebra.FunctionFieldKaehlerAnnihilation
import FormalDerivative.Algebra.FunctionFieldInfinityKaehlerAnnihilation
import FormalDerivative.Algebra.FunctionFieldInfinitySharpLocalBound
import FormalDerivative.Algebra.FunctionFieldInfinityKaehlerTrace

/-!
# 无条件的 Kähler 零化与无条件的锐 Mason 定理

用「整基 + 迹对偶基」证明 `𝔇 • Ω ⊆ B • dX`（有限图）与 `𝔇_∞ • Ω ⊆ B_∞ • dY`
（倒数图），从而消去此前定理中的 `hann_fin` / `hann_inf` 假设。于是锐 Mason 不等式

`−(deg(𝔇 + E∞)) ≤ minDeg + #S`

对**任意**有限可分 `K/F(X)` 无条件成立；经典形式 `2 − 2g ≤ …` 仅剩典范次数
`deg(𝔇 + E∞) = 2g − 2` 一个显式输入。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors IntermediateField.algebraAdjoinAdjoin
open Polynomial FunctionField

noncomputable section

set_option maxHeartbeats 2000000

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

/-- **锐 Mason–Stothers（无条件）**：对任意有限可分 `K/F(X)` 与满足
`W = c·Da − a·Dc ≠ 0` 的加法关系 `a + b = c`，

`−(deg(𝔇 + E∞)) ≤ minDeg(a,b,c) + #S`。

不再假设任何 Kähler 零化、迹积分性、conductor 或单原素条件。 -/
theorem mason_sharp_unconditional
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    {a b c W : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a + b = c)
    (hW : W = c * D a - a * D c) (hW0 : W ≠ 0) :
    -(fullDivisorDegree F K (differentDivisor F K +
        (infinityEinftySharp F K).embDomain Function.Embedding.inr)) ≤
      minOrderDegree F K a b c + spreadSupportDegree F K a b c :=
  SharpInfinity.mason_sharp_of_trace_integral_both F K D hD hDmap
    (trace_integral_of_kaehler_annihilates F K D hD hDmap
      (hann_fin_unconditional F K))
    (infinity_trace_integral_of_kaehler_annihilates F K D hD hDmap
      (hann_inf_unconditional F K))
    ha hb hc hab hW hW0

/-- **经典形式全函数域 abc（无条件，仅留典范次数输入）**：若
`deg(𝔇 + E∞) = 2g − 2`，则 `2 − 2g ≤ minDeg(a,b,c) + #S`。 -/
theorem mason_classical_of_canonical_degree
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    {a b c W : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a + b = c)
    (hW : W = c * D a - a * D c) (hW0 : W ≠ 0)
    (g : ℤ)
    (hdeg : fullDivisorDegree F K (differentDivisor F K +
      (infinityEinftySharp F K).embDomain Function.Embedding.inr) = 2 * g - 2) :
    2 - 2 * g ≤ minOrderDegree F K a b c + spreadSupportDegree F K a b c :=
  mason_classical_of_kaehler_annihilates_both F K D hD hDmap
    (hann_fin_unconditional F K) (hann_inf_unconditional F K)
    ha hb hc hab hW hW0 g hdeg

end

end FormalDerivative
