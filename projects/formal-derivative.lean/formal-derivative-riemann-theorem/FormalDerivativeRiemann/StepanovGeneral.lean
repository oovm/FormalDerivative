import FormalDerivativeRiemann.OddCharClosed
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

set_option maxHeartbeats 2000000
set_option autoImplicit false

/-!
# Stepanov 路线（一般 `f`）：特征和与 `f^h ± 1` 的根计数

对任意有限域 `F`（`q = #F` 为奇数）与任意多项式 `f : F[X]`，令
`h = q / 2 = (q-1)/2`。本文件把二次特征和

`S = Σ_{x∈F} η(f(x))`

化为 `f^h - 1` 与 `f^h + 1` 在 `F` 中的根数之差：

* `quadraticChar_eq_indicator`：逐点把 `η(a)` 写成 `[a^h = 1] - [a^h = -1]`；
* `sum_quadraticChar_eq_rootCount_sub`：`S = #roots(f^h - 1) - #roots(f^h + 1)`；
* `rootCount_partition`：`#roots(f^h-1) + #roots(f^h+1) + #roots(f) = q`；
* `abs_sum_quadraticChar_le_of_rootCount`：若两个根计数都
  `≤ (q - #roots f)/2 + C√q`，则 `|S| ≤ 2C√q`。

因此 Stepanov 的剩余数学任务被精确地归结为对 `f^h ± 1` 的根数估计；
对三次 `f`，`#roots f ≤ 3`。本文件不证明该根数估计。
-/

namespace FormalDerivativeRiemann

open Finset Polynomial
open scoped BigOperators

/-- 多项式在基域中的根数（不计重数）。 -/
noncomputable def rootCount (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (p : F[X]) : ℕ :=
  (Finset.univ.filter (fun x : F => p.eval x = 0)).card

section General

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- `2 * (q/2) = q - 1`。 -/
theorem two_mul_card_div_two (hF : ringChar F ≠ 2) :
    2 * (Fintype.card F / 2) = Fintype.card F - 1 :=
  Nat.two_mul_odd_div_two (FiniteField.odd_card_of_char_ne_two hF)

theorem card_div_two_pos (hF : ringChar F ≠ 2) : 0 < Fintype.card F / 2 :=
  Nat.div_pos Fintype.one_lt_card two_pos

/-- 逐点指示函数：`η(a) = [a^h = 1] - [a^h = -1]`。 -/
theorem quadraticChar_eq_indicator (hF : ringChar F ≠ 2) (a : F) :
    quadraticChar F a
      = (if a ^ (Fintype.card F / 2) = 1 then (1 : ℤ) else 0)
        - (if a ^ (Fintype.card F / 2) = -1 then (1 : ℤ) else 0) := by
  by_cases ha : a = 0
  · subst ha
    have hh : Fintype.card F / 2 ≠ 0 := (card_div_two_pos hF).ne'
    rw [quadraticChar_zero, zero_pow hh]
    have h1 : ¬ ((0 : F) = 1) := zero_ne_one
    have h2 : ¬ ((0 : F) = -1) := (neg_ne_zero.mpr one_ne_zero).symm
    have h1z : (if (0 : F) = 1 then (1 : ℤ) else 0) = 0 := ite_eq_right h1
    have h2z : (if (0 : F) = -1 then (1 : ℤ) else 0) = 0 := ite_eq_right h2
    rw [h1z, h2z]
    norm_num
  · have hpow := quadraticChar_eq_pow_of_char_ne_two (F := F) hF ha
    rw [hpow]
    by_cases h1 : a ^ (Fintype.card F / 2) = 1
    · have h2 : ¬ a ^ (Fintype.card F / 2) = -1 := by
        intro h2
        have hEq : (1 : F) = -1 := h1.symm.trans h2
        have hzero : (2 : F) = 0 := by linear_combination hEq
        exact (Ring.two_ne_zero hF) hzero
      have hL : (if a ^ (Fintype.card F / 2) = 1 then (1 : ℤ) else -1) = 1 :=
        ite_eq_left h1
      have h1z : (if a ^ (Fintype.card F / 2) = 1 then (1 : ℤ) else 0) = 1 :=
        ite_eq_left h1
      have h2z : (if a ^ (Fintype.card F / 2) = -1 then (1 : ℤ) else 0) = 0 :=
        ite_eq_right h2
      rw [hL, h1z, h2z]
      norm_num
    · have h2 : a ^ (Fintype.card F / 2) = -1 := by
        rcases FiniteField.pow_dichotomy (F := F) hF ha with h | h
        · exact absurd h h1
        · exact h
      have hL : (if a ^ (Fintype.card F / 2) = 1 then (1 : ℤ) else -1) = -1 :=
        ite_eq_right h1
      have h1z : (if a ^ (Fintype.card F / 2) = 1 then (1 : ℤ) else 0) = 0 :=
        ite_eq_right h1
      have h2z : (if a ^ (Fintype.card F / 2) = -1 then (1 : ℤ) else 0) = 1 :=
        ite_eq_left h2
      rw [hL, h1z, h2z]
      norm_num

/-- **特征和 = 两个根计数之差**。 -/
theorem sum_quadraticChar_eq_rootCount_sub (hF : ringChar F ≠ 2) (f : F[X]) :
    (∑ x : F, quadraticChar F (f.eval x))
      = (rootCount F (f ^ (Fintype.card F / 2) - 1) : ℤ)
        - (rootCount F (f ^ (Fintype.card F / 2) + 1) : ℤ) := by
  classical
  have hpoint : ∀ x : F, quadraticChar F (f.eval x)
      = (if (f.eval x) ^ (Fintype.card F / 2) = 1 then (1 : ℤ) else 0)
        - (if (f.eval x) ^ (Fintype.card F / 2) = -1 then (1 : ℤ) else 0) :=
    fun x => quadraticChar_eq_indicator (F := F) hF (f.eval x)
  have hset1 : (Finset.univ.filter (fun x : F => (f.eval x) ^ (Fintype.card F / 2) = 1))
      = (Finset.univ.filter
          (fun x : F => (f ^ (Fintype.card F / 2) - 1).eval x = 0)) := by
    apply Finset.filter_congr
    intro x _
    simp [eval_sub, eval_pow, eval_one, sub_eq_zero]
  have hset2 : (Finset.univ.filter (fun x : F => (f.eval x) ^ (Fintype.card F / 2) = -1))
      = (Finset.univ.filter
          (fun x : F => (f ^ (Fintype.card F / 2) + 1).eval x = 0)) := by
    apply Finset.filter_congr
    intro x _
    simp [eval_add, eval_pow, eval_one, add_eq_zero_iff_eq_neg]
  rw [Finset.sum_congr rfl (fun x _ => hpoint x), Finset.sum_sub_distrib]
  simp only [Finset.sum_boole]
  rw [hset1, hset2]
  simp [rootCount]

/-- 逐点三分：`f(x)=0`、`f(x)^h=1`、`f(x)^h=-1` 恰有一个成立。 -/
private theorem indicator_three_sum_eq_one (hF : ringChar F ≠ 2) (f : F[X]) (x : F) :
    (if (f ^ (Fintype.card F / 2) - 1).eval x = 0 then (1 : ℕ) else 0)
      + (if (f ^ (Fintype.card F / 2) + 1).eval x = 0 then (1 : ℕ) else 0)
      + (if f.eval x = 0 then (1 : ℕ) else 0) = 1 := by
  classical
  by_cases hx : f.eval x = 0
  · have hh : Fintype.card F / 2 ≠ 0 := (card_div_two_pos hF).ne'
    have h1 : (f ^ (Fintype.card F / 2) - 1).eval x ≠ 0 := by
      rw [eval_sub, eval_pow, eval_one, hx, zero_pow hh]
      norm_num
    have h2 : (f ^ (Fintype.card F / 2) + 1).eval x ≠ 0 := by
      rw [eval_add, eval_pow, eval_one, hx, zero_pow hh]
      norm_num
    have hx' : (if f.eval x = 0 then (1 : ℕ) else 0) = 1 := ite_eq_left hx
    have h1' : (if (f ^ (Fintype.card F / 2) - 1).eval x = 0 then (1 : ℕ) else 0) = 0 :=
      ite_eq_right h1
    have h2' : (if (f ^ (Fintype.card F / 2) + 1).eval x = 0 then (1 : ℕ) else 0) = 0 :=
      ite_eq_right h2
    rw [h1', h2', hx']
  · have hpow : (f.eval x) ^ (Fintype.card F / 2) = 1
        ∨ (f.eval x) ^ (Fintype.card F / 2) = -1 := by
      have hsq : ((f.eval x) ^ (Fintype.card F / 2)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm (Fintype.card F / 2) 2, two_mul_card_div_two hF,
          FiniteField.pow_card_sub_one_eq_one (f.eval x) hx]
      exact sq_eq_one_iff.mp hsq
    rcases hpow with hp | hp
    · have h1 : (f ^ (Fintype.card F / 2) - 1).eval x = 0 := by
        rw [eval_sub, eval_pow, eval_one, hp, sub_self]
      have h2 : (f ^ (Fintype.card F / 2) + 1).eval x ≠ 0 := by
        rw [eval_add, eval_pow, eval_one, hp]
        intro h
        have hzero : (2 : F) = 0 := by linear_combination h
        exact (Ring.two_ne_zero hF) hzero
      have hx' : (if f.eval x = 0 then (1 : ℕ) else 0) = 0 := ite_eq_right hx
      have h1' : (if (f ^ (Fintype.card F / 2) - 1).eval x = 0 then (1 : ℕ) else 0) = 1 :=
        ite_eq_left h1
      have h2' : (if (f ^ (Fintype.card F / 2) + 1).eval x = 0 then (1 : ℕ) else 0) = 0 :=
        ite_eq_right h2
      rw [h1', h2', hx']
    · have h1 : (f ^ (Fintype.card F / 2) - 1).eval x ≠ 0 := by
        rw [eval_sub, eval_pow, eval_one, hp]
        intro h
        have hzero : (2 : F) = 0 := by linear_combination -h
        exact (Ring.two_ne_zero hF) hzero
      have h2 : (f ^ (Fintype.card F / 2) + 1).eval x = 0 := by
        rw [eval_add, eval_pow, eval_one, hp]
        ring
      have hx' : (if f.eval x = 0 then (1 : ℕ) else 0) = 0 := ite_eq_right hx
      have h1' : (if (f ^ (Fintype.card F / 2) - 1).eval x = 0 then (1 : ℕ) else 0) = 0 :=
        ite_eq_right h1
      have h2' : (if (f ^ (Fintype.card F / 2) + 1).eval x = 0 then (1 : ℕ) else 0) = 1 :=
        ite_eq_left h2
      rw [h1', h2', hx']

/-- **根计数分割**：`#roots(f^h-1) + #roots(f^h+1) + #roots(f) = q`。 -/
theorem rootCount_partition (hF : ringChar F ≠ 2) (f : F[X]) :
    rootCount F (f ^ (Fintype.card F / 2) - 1)
      + rootCount F (f ^ (Fintype.card F / 2) + 1) + rootCount F f
      = Fintype.card F := by
  classical
  have h := Finset.sum_congr rfl (fun x (_ : x ∈ Finset.univ) =>
    indicator_three_sum_eq_one (F := F) hF f x)
  simp only [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one] at h
  simpa [rootCount] using h

/-- 纯算术：`A + B + r = q` 且 `A, B ≤ (q-r)/2 + C√q`，则 `|A - B| ≤ 2C√q`。 -/
theorem abs_sub_le_of_rootCount_bounds {A B r q C s : ℝ}
    (hpart : A + B + r = q) (hA : A ≤ (q - r) / 2 + C * s)
    (hB : B ≤ (q - r) / 2 + C * s) : |A - B| ≤ 2 * C * s := by
  rw [abs_le]
  constructor <;> linarith

/-- **Stepanov 归约**：两个根计数接近 `(q - #roots f)/2` 时，特征和满足平方根界。 -/
theorem abs_sum_quadraticChar_le_of_rootCount
    (hF : ringChar F ≠ 2) (f : F[X]) {C : ℝ}
    (hsep : (rootCount F (f ^ (Fintype.card F / 2) - 1) : ℝ)
      ≤ ((Fintype.card F : ℝ) - (rootCount F f : ℝ)) / 2
        + C * Real.sqrt (Fintype.card F : ℝ))
    (hnonsep : (rootCount F (f ^ (Fintype.card F / 2) + 1) : ℝ)
      ≤ ((Fintype.card F : ℝ) - (rootCount F f : ℝ)) / 2
        + C * Real.sqrt (Fintype.card F : ℝ)) :
    |((∑ x : F, quadraticChar F (f.eval x) : ℤ) : ℝ)|
      ≤ 2 * C * Real.sqrt (Fintype.card F : ℝ) := by
  have hS : ((∑ x : F, quadraticChar F (f.eval x) : ℤ) : ℝ)
      = (rootCount F (f ^ (Fintype.card F / 2) - 1) : ℝ)
        - (rootCount F (f ^ (Fintype.card F / 2) + 1) : ℝ) := by
    exact_mod_cast sum_quadraticChar_eq_rootCount_sub (F := F) hF f
  have hpart : (rootCount F (f ^ (Fintype.card F / 2) - 1) : ℝ)
      + (rootCount F (f ^ (Fintype.card F / 2) + 1) : ℝ) + (rootCount F f : ℝ)
      = (Fintype.card F : ℝ) := by
    exact_mod_cast rootCount_partition (F := F) hF f
  rw [hS]
  exact abs_sub_le_of_rootCount_bounds hpart hsep hnonsep

/-- 非零多项式的根数不超过次数。 -/
theorem rootCount_le_natDegree (f : F[X]) (hf : f ≠ 0) :
    rootCount F f ≤ f.natDegree := by
  classical
  have hsubset : (Finset.univ.filter (fun x : F => f.eval x = 0))
      ⊆ f.roots.toFinset := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf]
    exact hx.2
  calc rootCount F f ≤ f.roots.toFinset.card := Finset.card_le_card hsubset
    _ ≤ f.roots.card := Multiset.toFinset_card_le f.roots
    _ ≤ f.natDegree := Polynomial.card_roots' f

/-- 三次 `f` 的根数至多 `3`。 -/
theorem rootCount_cubic_le (f : F[X]) (hf : f ≠ 0) (hdeg : f.natDegree = 3) :
    rootCount F f ≤ 3 := by
  have h := rootCount_le_natDegree (F := F) f hf
  omega

end General

end FormalDerivativeRiemann
