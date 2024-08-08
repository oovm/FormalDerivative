import Mathlib.Data.List.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

/-!
# 分支词、前缀和与仿射重数权

把连续除以 2 合并后，考拉兹迭代的奇数步写成

    2 ^ a_i * n_{i+1} = 3 * n_i + 1,   a_i = v₂ (3 * n_i + 1).

一个分支词是一列正整数 `a_0, …, a_{r-1}`。本文件只收集与整除性无关的组合数据：

* `prefixSum w j = S_j = a_0 + … + a_{j-1}`；
* `weight w = B = Σ_j 3^{r-1-j} 2^{S_j}`，即把每次加一的贡献折算到终点；
* `iterate w n` 是沿词前进 `r` 步后的值；
* `Realizes w n` 表示 `n` 的轨迹确实逐步取到给定指数（每一步除完后为奇数）。

`weight` 是下降判据里唯一依赖「加一」位置的组合量；它是否被整数实现，
由 `Realization` 中的同余条件决定，两者不能互相替代。
-/

namespace FormalDerivativeCollatz

/-! ## 前缀和 -/

/-- 分支词的前缀和 `S_j = a_0 + … + a_{j-1}`。 -/
def prefixSum (w : List ℕ) (j : ℕ) : ℕ := (w.take j).sum

@[simp] theorem prefixSum_zero (w : List ℕ) : prefixSum w 0 = 0 := rfl

/-- 前缀和向前走一步：并入第 `j` 个指数。 -/
theorem prefixSum_succ (w : List ℕ) (j : ℕ) :
    prefixSum w (j + 1) = prefixSum w j + w.getD j 0 := by
  induction w generalizing j with
  | nil => simp [prefixSum]
  | cons a w ih =>
      cases j with
      | zero => simp [prefixSum]
      | succ j =>
          have h₂ : prefixSum (a :: w) (j + 1 + 1) = a + prefixSum w (j + 1) := by
            simp [prefixSum]
          have h₁ : prefixSum (a :: w) (j + 1) = a + prefixSum w j := by
            simp [prefixSum]
          rw [h₂, h₁, List.getD_cons_succ, ih j]
          omega

@[simp] theorem prefixSum_cons_zero (a : ℕ) (w : List ℕ) : prefixSum (a :: w) 0 = 0 := rfl

/-- 词首并进一个指数后的前缀和。 -/
theorem prefixSum_cons_succ (a : ℕ) (w : List ℕ) (j : ℕ) :
    prefixSum (a :: w) (j + 1) = a + prefixSum w j := by
  simp [prefixSum]

@[simp] theorem prefixSum_length (w : List ℕ) : prefixSum w w.length = w.sum := by
  simp [prefixSum]

/-- 前缀和不超过总和。 -/
theorem prefixSum_le_sum (w : List ℕ) (j : ℕ) : prefixSum w j ≤ w.sum := by
  conv_rhs => rw [← List.take_append_drop j w]
  rw [List.sum_append]
  exact Nat.le_add_right _ _

/-! ## 加一重数权 -/

/-- 加一重数权 `B`：把每次 `+1` 的贡献折算到终点的组合系数。 -/
def weight : List ℕ → ℕ
  | [] => 0
  | a :: w => 3 ^ w.length + 2 ^ a * weight w

@[simp] theorem weight_nil : weight [] = 0 := rfl

@[simp] theorem weight_cons (a : ℕ) (w : List ℕ) :
    weight (a :: w) = 3 ^ w.length + 2 ^ a * weight w := rfl

/-- `B` 的求和闭式：`Σ_j 3^{r-1-j} 2^{S_j}`。 -/
theorem weight_eq_sum (w : List ℕ) :
    weight w =
      ∑ j : Fin w.length, 3 ^ (w.length - 1 - (j : ℕ)) * 2 ^ prefixSum w (j : ℕ) := by
  induction w with
  | nil => simp
  | cons a w ih =>
      rw [weight_cons, ih]
      simp only [List.length_cons]
      rw [Fin.sum_univ_succ]
      have hterm : ∀ i : Fin w.length,
          3 ^ (w.length + 1 - 1 - (i.succ : ℕ)) * 2 ^ prefixSum (a :: w) (i.succ : ℕ) =
            2 ^ a * (3 ^ (w.length - 1 - (i : ℕ)) * 2 ^ prefixSum w (i : ℕ)) := by
        intro i
        have hs : (i.succ : ℕ) = (i : ℕ) + 1 := rfl
        rw [hs, prefixSum_cons_succ a w (i : ℕ), pow_add]
        have hx : w.length + 1 - 1 - ((i : ℕ) + 1) = w.length - 1 - (i : ℕ) := by omega
        rw [hx]
        ring
      rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.mul_sum]
      simp

/-- 仿射分子：沿词走 `r` 步后 `2^{S_r} n_r = 3^r n + B`。 -/
def affineNum (w : List ℕ) (n : ℕ) : ℕ := 3 ^ w.length * n + weight w

/-! ## 分支迭代与实现 -/

/-- 沿分支词前进：每步 `n ↦ (3n+1)/2^a`。 -/
def iterate : List ℕ → ℕ → ℕ
  | [], n => n
  | a :: w, n => iterate w ((3 * n + 1) / 2 ^ a)

@[simp] theorem iterate_nil (n : ℕ) : iterate [] n = n := rfl

@[simp] theorem iterate_cons (a : ℕ) (w : List ℕ) (n : ℕ) :
    iterate (a :: w) n = iterate w ((3 * n + 1) / 2 ^ a) := rfl

/-- 分支词 `w` 被 `n` 实现：每一步的除 2 指数恰为词中的指数。

「恰为」由两点共同保证：`2^a ∣ 3n+1` 给出整除，`Odd ((3n+1)/2^a)` 排除
多除一次的情形。只检查末端分子被 `2^{S_r}` 整除会混入别的分支。 -/
def Realizes : List ℕ → ℕ → Prop
  | [], _ => True
  | a :: w, n =>
      2 ^ a ∣ 3 * n + 1 ∧ Odd ((3 * n + 1) / 2 ^ a) ∧ Realizes w ((3 * n + 1) / 2 ^ a)

theorem realizes_nil (n : ℕ) : Realizes [] n := trivial

theorem realizes_cons (a : ℕ) (w : List ℕ) (n : ℕ) :
    Realizes (a :: w) n ↔
      2 ^ a ∣ 3 * n + 1 ∧ Odd ((3 * n + 1) / 2 ^ a) ∧
        Realizes w ((3 * n + 1) / 2 ^ a) :=
  Iff.rfl

/-- 清零分母形式的不变量：实现词时 `2^{S_r} · iterate = 3^r n + B`。 -/
theorem iterate_mul_pow_sum : ∀ (w : List ℕ) (n : ℕ), Realizes w n →
    2 ^ w.sum * iterate w n = 3 ^ w.length * n + weight w := by
  intro w
  induction w with
  | nil =>
      intro n _
      simp [iterate]
  | cons a w ih =>
      intro n h
      obtain ⟨hdiv, -, htail⟩ := (realizes_cons a w n).mp h
      have hx : 2 ^ a * ((3 * n + 1) / 2 ^ a) = 3 * n + 1 := by
        rw [Nat.mul_comm]
        exact Nat.div_mul_cancel hdiv
      have hIH := ih ((3 * n + 1) / 2 ^ a) htail
      calc 2 ^ (a :: w).sum * iterate (a :: w) n
          = 2 ^ a * (2 ^ w.sum * iterate w ((3 * n + 1) / 2 ^ a)) := by
            rw [iterate_cons, List.sum_cons, pow_add]
            ring
        _ = 2 ^ a * (3 ^ w.length * ((3 * n + 1) / 2 ^ a) + weight w) := by rw [hIH]
        _ = 3 ^ w.length * (2 ^ a * ((3 * n + 1) / 2 ^ a)) + 2 ^ a * weight w := by ring
        _ = 3 ^ w.length * (3 * n + 1) + 2 ^ a * weight w := by rw [hx]
        _ = 3 ^ (a :: w).length * n + weight (a :: w) := by
            rw [List.length_cons, weight_cons]
            ring

/-- 实现词时 `iterate` 等于仿射分子除以 `2^{S_r}`。 -/
theorem iterate_eq_affineNum_div {w : List ℕ} {n : ℕ} (h : Realizes w n) :
    iterate w n = affineNum w n / 2 ^ w.sum := by
  unfold affineNum
  rw [← iterate_mul_pow_sum w n h]
  exact (Nat.mul_div_cancel_left _ (Nat.two_pow_pos w.sum)).symm

end FormalDerivativeCollatz
