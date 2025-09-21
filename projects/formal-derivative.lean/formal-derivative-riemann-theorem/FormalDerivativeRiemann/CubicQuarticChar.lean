import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.RingTheory.RootsOfUnity.Complex

set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 三阶与四阶乘性特征：存在性与取值（逻辑块 F2-c1）

对角曲线 `y³ = x⁴ − 1` 的一般层 Weil 界需要两类乘性特征：

* 3 阶特征 `χ₃`（用于计数 `y³ = a` 的解数）；
* 4 阶特征 `χ₄`（用于展开 `x⁴ − 1` 的对角结构）。

本文件用 mathlib 的 `MulChar.exists_mulChar_orderOf` 构造它们
（输入：`n ∣ q−1` 与 ℂ 中的本原 `n` 次单位根 `exp (2πI/n)`），
并给出非零取值是 `n` 次单位根、以及三次单位根几何和的二分结论：

* `exists_cubic_char`：`3 ∣ q−1` ⇒ 存在 `orderOf χ = 3` 的 `χ : MulChar F ℂ`；
* `exists_quartic_char`：`4 ∣ q−1` ⇒ 存在 `orderOf χ = 4` 的 `χ`；
* `cubic_char_pow_three` / `quartic_char_pow_four`：`a ≠ 0` 时 `χ a ^ n = 1`；
* `cubic_geom_sum`：`w³ = 1` 时 `1 + w + w² = 3`（`w = 1`）或 `0`（`w ≠ 1`）——
  这正是"`a` 是立方时为 3、否则为 0"的局部因子来源。

下一块（F2-c2）用它们证明纤维恒等式
`#(y³ = a) = 1 + χ₃(a) + χ₃(a)²`（`χ₃(0) = 0`）。
-/

namespace FormalDerivativeRiemann

/-- **3 阶特征存在**：`3 ∣ q−1` 时存在阶为 3 的 `χ : F → ℂ`。 -/
theorem exists_cubic_char {F : Type*} [Field F] [Fintype F] (h : 3 ∣ Fintype.card F - 1) :
    ∃ χ : MulChar F ℂ, orderOf χ = 3 :=
  MulChar.exists_mulChar_orderOf (F := F) (R := ℂ) (n := 3) h
    (hζ := Complex.isPrimitiveRoot_exp 3 (by norm_num))

/-- **4 阶特征存在**：`4 ∣ q−1` 时存在阶为 4 的 `χ : F → ℂ`。 -/
theorem exists_quartic_char {F : Type*} [Field F] [Fintype F] (h : 4 ∣ Fintype.card F - 1) :
    ∃ χ : MulChar F ℂ, orderOf χ = 4 :=
  MulChar.exists_mulChar_orderOf (F := F) (R := ℂ) (n := 4) h
    (hζ := Complex.isPrimitiveRoot_exp 4 (by norm_num))

/-- 3 阶特征的非零取值是三次单位根。 -/
theorem cubic_char_pow_three {F : Type*} [Field F] [Fintype F] {χ : MulChar F ℂ}
    (hχ : orderOf χ = 3) {a : F} (ha : a ≠ 0) : χ a ^ 3 = 1 := by
  have hpow : χ ^ 3 = 1 := by rw [← hχ]; exact pow_orderOf_eq_one χ
  have h := congrArg (fun ψ : MulChar F ℂ => ψ a) hpow
  rw [MulChar.pow_apply' χ (by norm_num)] at h
  simpa [MulChar.one_apply ha.isUnit] using h

/-- 4 阶特征的非零取值是四次单位根。 -/
theorem quartic_char_pow_four {F : Type*} [Field F] [Fintype F] {χ : MulChar F ℂ}
    (hχ : orderOf χ = 4) {a : F} (ha : a ≠ 0) : χ a ^ 4 = 1 := by
  have hpow : χ ^ 4 = 1 := by rw [← hχ]; exact pow_orderOf_eq_one χ
  have h := congrArg (fun ψ : MulChar F ℂ => ψ a) hpow
  rw [MulChar.pow_apply' χ (by norm_num)] at h
  simpa [MulChar.one_apply ha.isUnit] using h

/-- **三次单位根的几何和**：`w³ = 1` 时，`w = 1` 给 `3`，`w ≠ 1` 给 `0`。 -/
theorem cubic_geom_sum (w : ℂ) (h3 : w ^ 3 = 1) :
    (w = 1 → 1 + w + w ^ 2 = 3) ∧ (w ≠ 1 → 1 + w + w ^ 2 = 0) := by
  constructor
  · intro hw
    rw [hw]
    norm_num
  · intro hw
    have hfac : (w - 1) * (1 + w + w ^ 2) = 0 := by
      have h : w ^ 3 - 1 = (w - 1) * (1 + w + w ^ 2) := by ring
      rw [← h, h3, sub_self]
    rcases mul_eq_zero.mp hfac with h | h
    · exact absurd (sub_eq_zero.mp h) hw
    · exact h

end FormalDerivativeRiemann
