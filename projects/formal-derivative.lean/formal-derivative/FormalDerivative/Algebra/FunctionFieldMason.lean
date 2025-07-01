import FormalDerivative.Algebra.FunctionFieldRadical

/-!
# Mason–Stothers 的代数装配

本文件把“导子化”证明的两个分析输入抽象成假设，并证明它们足以推出
Mason–Stothers 不等式：

* **局部阶不等式**（`hlocal`）：在完全位置集上存在典范除子 `E`（即 `div (dX)`），使
  `E P + ord_P W ≥ (max + min){ord_P a, ord_P b, ord_P c} − 1_{P ∈ S}`，
  其中 `W = c·Da − a·Dc` 是 Wronskian；
* **典范除子次数**（`hE`）：`deg E = 2g − 2`（Riemann–Roch / 亏格 `g` 的定义式，
  有理函数域时 `g = 0`）。

结论是 Benedetto 形式的函数域 abc：

`minDeg + #S ≥ 2 − 2g`，即 `Σ_v min{v(a),v(b),v(c)}·deg v ≥ (2 − 2g) − #S`。

装配只用已建立的除子簿记：逐点比较 `fullDivisorDegree_le_of_apply_le`、
次数配平 `maxOrderDegree_add_two_mul_minOrderDegree` 与根基次数 `#S`。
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

/-- 除子次数对取负取负。 -/
theorem fullDivisorDegree_neg (D : Place F K →₀ ℤ) :
    fullDivisorDegree F K (-D) = -fullDivisorDegree F K D := by
  rw [fullDivisorDegree_eq_sum_support, fullDivisorDegree_eq_sum_support,
    Finsupp.support_neg, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl ?_
  intro P _
  rw [Finsupp.neg_apply]
  ring

/-- 三个主除子的“局部下界除子”：`max + min − (离散度的根基)`。 -/
noncomputable def localBoundDivisor (a b c : K) : Place F K →₀ ℤ :=
  divisorMax F K (trueDivisorFinsupp F K a) (trueDivisorFinsupp F K b)
      (trueDivisorFinsupp F K c) +
    divisorMin F K (trueDivisorFinsupp F K a) (trueDivisorFinsupp F K b)
      (trueDivisorFinsupp F K c) +
    (-(divisorRadical F K (divisorSpread F K (trueDivisorFinsupp F K a)
      (trueDivisorFinsupp F K b) (trueDivisorFinsupp F K c))))

/-- 局部下界除子的次数等于 `−minDeg − #S`。 -/
theorem fullDivisorDegree_localBoundDivisor {a b c : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a + b = c) (hc : c ≠ 0) :
    fullDivisorDegree F K (localBoundDivisor F K a b c) =
      -(minOrderDegree F K a b c + spreadSupportDegree F K a b c) := by
  have h1 : fullDivisorDegree F K (localBoundDivisor F K a b c) =
      maxOrderDegree F K a b c + minOrderDegree F K a b c -
        spreadSupportDegree F K a b c := by
    rw [localBoundDivisor, fullDivisorDegree_add, fullDivisorDegree_add, fullDivisorDegree_neg,
      fullDivisorDegree_divisorRadical]
    simp only [maxOrderDegree, minOrderDegree, spreadSupportDegree]
    ring
  rw [h1]
  have hbal := maxOrderDegree_add_two_mul_minOrderDegree F K ha hb h hc
  linarith

/-- **Mason–Stothers 装配**：局部阶不等式与典范除子次数推出函数域 abc。

`W = c·Da − a·Dc ≠ 0` 是 Wronskian，`E` 是 `div(dX)`（典范除子），
`hE : deg E = 2g − 2`，`hlocal` 是逐位置导子阶不等式。 -/
theorem mason_of_local_bounds {a b c W : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : a + b = c) (hW : W ≠ 0) (g : ℤ) (E : Place F K →₀ ℤ)
    (hE : fullDivisorDegree F K E = 2 * g - 2)
    (hlocal : ∀ P : Place F K,
      E P + trueDivisorFinsupp F K W P ≥ localBoundDivisor F K a b c P) :
    2 - 2 * g ≤ minOrderDegree F K a b c + spreadSupportDegree F K a b c := by
  -- 逐点不等式取次数
  have hle : fullDivisorDegree F K (localBoundDivisor F K a b c) ≤
      fullDivisorDegree F K (E + trueDivisorFinsupp F K W) := by
    refine fullDivisorDegree_le_of_apply_le F K ?_
    intro P
    rw [Finsupp.add_apply]
    exact hlocal P
  have hL : fullDivisorDegree F K (E + trueDivisorFinsupp F K W) = 2 * g - 2 := by
    have hW0 : fullDivisorDegree F K (trueDivisorFinsupp F K W) = 0 :=
      trueDivisorDegree_eq_zero F K hW
    rw [fullDivisorDegree_add, hE, hW0]
    ring
  have hR : fullDivisorDegree F K (localBoundDivisor F K a b c) =
      -(minOrderDegree F K a b c + spreadSupportDegree F K a b c) :=
    fullDivisorDegree_localBoundDivisor F K ha hb h hc
  rw [hR, hL] at hle
  linarith

end

end FormalDerivative
