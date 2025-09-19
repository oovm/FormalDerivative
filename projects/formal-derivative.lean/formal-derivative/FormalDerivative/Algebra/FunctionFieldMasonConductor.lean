import FormalDerivative.Algebra.FunctionFieldLocalBoundConductor

/-!
# 导子化 Mason–Stothers 的一般亏格装配

把有限位置的导子化局部界（`finitePlace_localBound_conductor`）装进
`mason_of_local_bounds` 的骨架，得到一般函数域 abc 的**导子化形式**：

`−deg(divisorOfDifferential) ≤ minDeg + #S`

其中典范除子候选 `E = differentDivisor + Einfty`：有限分量是分歧理想重数（已证），
无穷远分量 `Einfty` 是显式假设——它正是下一步（倒数图的 monogenic 局部界）要关闭的
唯一缺口。本文件同时给出无亏格、无奇偶性的装配引理
`mason_of_local_bounds_neg`：局部界直接推出 `−deg E ≤ minDeg + #S`，
不需要 `deg E = 2g − 2` 的奇偶性。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors
open Polynomial FunctionField

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

noncomputable section

set_option maxHeartbeats 2000000

/-- **无亏格装配**：局部界直接给出 `−deg E ≤ minDeg + #S`。

与 `mason_of_local_bounds` 同骨架，但去掉 `g` 与 `deg E = 2g − 2` 假设：
典范除子候选的次数就是右端的几何修正项，不需要奇偶性。 -/
theorem mason_of_local_bounds_neg {a b c W : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : a + b = c) (hW : W ≠ 0) (E : Place F K →₀ ℤ)
    (hlocal : ∀ P : Place F K,
      E P + trueDivisorFinsupp F K W P ≥ localBoundDivisor F K a b c P) :
    -(fullDivisorDegree F K E) ≤
      minOrderDegree F K a b c + spreadSupportDegree F K a b c := by
  have hle : fullDivisorDegree F K (localBoundDivisor F K a b c) ≤
      fullDivisorDegree F K (E + trueDivisorFinsupp F K W) := by
    refine fullDivisorDegree_le_of_apply_le F K ?_
    intro P
    rw [Finsupp.add_apply]
    exact hlocal P
  have hW0 : fullDivisorDegree F K (trueDivisorFinsupp F K W) = 0 :=
    trueDivisorDegree_eq_zero F K hW
  have hL : fullDivisorDegree F K (E + trueDivisorFinsupp F K W) =
      fullDivisorDegree F K E := by
    rw [fullDivisorDegree_add, hW0, add_zero]
  have hR : fullDivisorDegree F K (localBoundDivisor F K a b c) =
      -(minOrderDegree F K a b c + spreadSupportDegree F K a b c) :=
    fullDivisorDegree_localBoundDivisor F K ha hb h hc
  rw [hR, hL] at hle
  linarith

/-- **导子化 Mason（一般函数域，有限部分已关闭）**：
典范除子候选取 `E = differentDivisor + Einfty`（`Einfty` 支撑在无穷远位置）。
有限位置的局部界由分歧理想证明；无穷远位置作为显式假设。
结论：`−deg E ≤ minDeg + #S`。 -/
theorem mason_conductorized
    (θ : ringOfIntegers F K)
    (hmon : (Algebra.adjoin F[X] {θ} : Subalgebra F[X] (ringOfIntegers F K)) = ⊤)
    (hmono : Algebra.adjoin F⟮X⟯ {(θ : K)} = ⊤)
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    {a b c W : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a + b = c)
    (hW : W = c * D a - a * D c) (hW0 : W ≠ 0)
    (Einfty : InfinityPlace F K →₀ ℤ)
    (hinf : ∀ Q : InfinityPlace F K,
      Einfty Q + trueDivisorFinsupp F K W (Sum.inr Q) ≥
        localBoundDivisor F K a b c (Sum.inr Q)) :
    -(fullDivisorDegree F K (differentDivisor F K +
        Einfty.embDomain Function.Embedding.inr)) ≤
      minOrderDegree F K a b c + spreadSupportDegree F K a b c := by
  classical
  refine mason_of_local_bounds_neg F K ha hb hc hab hW0
    (differentDivisor F K + Einfty.embDomain Function.Embedding.inr) ?_
  intro P
  rcases P with Q | Q
  · rw [Finsupp.add_apply,
      Finsupp.embDomain_of_notMem_range Function.Embedding.inr Einfty (Sum.inl Q)
        (by rintro ⟨y, hy⟩; cases hy),
      add_zero]
    exact finitePlace_localBound_conductor F K θ hmon hmono D hD hDmap
      ha hb hc hab hW hW0 Q
  · have h1 : differentDivisor F K (Sum.inr Q) = 0 := differentDivisor_inr F K Q
    have h2 :
        (Einfty.embDomain (Function.Embedding.inr (α := FinitePlace F K))) (Sum.inr Q) =
          Einfty Q :=
      Finsupp.embDomain_apply_self (Function.Embedding.inr (α := FinitePlace F K)) Einfty Q
    rw [Finsupp.add_apply, h1, h2, zero_add]
    exact hinf Q

end

end FormalDerivative
