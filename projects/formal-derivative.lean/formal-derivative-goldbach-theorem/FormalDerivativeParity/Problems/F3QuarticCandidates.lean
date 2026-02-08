import Mathlib

/-!
# 四次切片：两个不可约候选的无根性

§7.3 的偶四次分类 $T^4+aT^2+b$ 中，唯一可能不可约的两个候选是
$T^4+T^2+2$ 与 $T^4+2T^2+2$（$b=2,a\ne0$）。本模块机器化它们的**无根性**：
在 $\mathbb F_3$ 的全部三个点上取值非零。这是不可约性的必要条件；
完整不可约性可用 `irreducible_of_deg4` 经「无一次/二次因子」见证补上。
-/

namespace FormalDerivativeParity

open Polynomial

/-- 候选一：$T^4+T^2+2$。 -/
noncomputable def Q41 : (ZMod 3)[X] := X ^ 4 + X ^ 2 + 2

/-- 候选二：$T^4+2T^2+2$。 -/
noncomputable def Q42 : (ZMod 3)[X] := X ^ 4 + 2 * X ^ 2 + 2

/-- $T^4+T^2+2$ 在 $\mathbb F_3$ 上无根。 -/
theorem Q41_no_root : ∀ a : ZMod 3, Q41.eval a ≠ 0 := by
  intro a
  have ha : a = ((a.val : ℕ) : ZMod 3) := (ZMod.natCast_zmod_val a).symm
  have hv : a.val < 3 := ZMod.val_lt a
  have h0 : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 := by omega
  rcases h0 with h0 | h1 | h2
  · rw [ha, h0, Nat.cast_zero]
    simp [Q41, Polynomial.eval_add, Polynomial.eval_pow]
    decide
  · rw [ha, h1, Nat.cast_one]
    simp [Q41, Polynomial.eval_add, Polynomial.eval_pow]
    decide
  · rw [ha, h2, Nat.cast_ofNat]
    simp [Q41, Polynomial.eval_add, Polynomial.eval_pow]
    decide

/-- $T^4+2T^2+2$ 在 $\mathbb F_3$ 上无根。 -/
theorem Q42_no_root : ∀ a : ZMod 3, Q42.eval a ≠ 0 := by
  intro a
  have ha : a = ((a.val : ℕ) : ZMod 3) := (ZMod.natCast_zmod_val a).symm
  have hv : a.val < 3 := ZMod.val_lt a
  have h0 : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 := by omega
  rcases h0 with h0 | h1 | h2
  · rw [ha, h0, Nat.cast_zero]
    simp [Q42, Polynomial.eval_add, Polynomial.eval_pow]
    decide
  · rw [ha, h1, Nat.cast_one]
    simp [Q42, Polynomial.eval_add, Polynomial.eval_pow]
    decide
  · rw [ha, h2, Nat.cast_ofNat]
    simp [Q42, Polynomial.eval_add, Polynomial.eval_pow]
    decide

/-- 无根 $\Rightarrow$ 无一次因子（候选一）。 -/
theorem Q41_no_linear : ∀ a : ZMod 3, ¬ (X - C a) ∣ Q41 := by
  intro a hdvd
  exact Q41_no_root a ((dvd_iff_isRoot).mp hdvd)

/-- 无根 $\Rightarrow$ 无一次因子（候选二）。 -/
theorem Q42_no_linear : ∀ a : ZMod 3, ¬ (X - C a) ∣ Q42 := by
  intro a hdvd
  exact Q42_no_root a ((dvd_iff_isRoot).mp hdvd)

end FormalDerivativeParity
