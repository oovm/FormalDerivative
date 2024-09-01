import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic

/-!
# 二次域的局部分解校准：分裂、惰性与分歧

本文件把 [10 计划](../../../../规划设计/formal-derivative/10-RH从有限域二次特征起步.md)
中数域侧的第一步写成可检查的局部恒等式。二次域 `K = ℚ(√D)` 的 Dedekind ζ 满足

`ζ_K(s) = ζ(s) · L(s, χ_D)`，

逐素数看就是局部因子恒等式。`u = p^{-s}` 时，左侧 `ζ` 的局部因子是 `(1-u)⁻¹`，
`L(s, χ_D)` 的局部因子是 `(1-χu)⁻¹`，其中

* 分裂：`χ = 1`，两侧都等于 `(1-u)⁻²`（`p` 上方两个素理想）；
* 惰性：`χ = -1`，两侧都等于 `(1-u²)⁻¹`（一个范数 `p²` 的素理想）；
* 分歧：`χ = 0`，两侧都等于 `(1-u)⁻¹`（一个范数 `p` 的素理想且带分歧）。

`idealCount` 给出范数 `p^m` 的整理想个数；`localSeries_matches_idealCount` 证明
`(1-u)⁻¹(1-χu)⁻¹` 的展开系数正是这个数。`dedekindLocal_*` 是三条局部因子恒等式。

边界：本文件不构造整体 ζ 函数或 Euler 乘积，也不证明二次互反给出的
“分裂类型 ↔ `χ_D(p)`”词典；后者是继承 Dirichlet 理论的独立输入。全实域的行列式
上下界（平均 Colmez 公式与 Brumer–Stark 误差）同样不在本文件，属于外部文献定理。
-/

namespace FormalDerivativeRiemann

open scoped BigOperators

/-- 二次域中有理素数的分裂类型。 -/
inductive SplittingType where
  | split
  | inert
  | ramified
  deriving DecidableEq, Repr

open SplittingType

/-- 与分裂类型对应的二次特征值。 -/
def splittingChi : SplittingType → ℂ
  | split => 1
  | inert => -1
  | ramified => 0

/-- 范数 `p^m` 的整理想个数。 -/
def idealCount : SplittingType → ℕ → ℕ
  | split, m => m + 1
  | inert, m => if Even m then 1 else 0
  | ramified, _ => 1

/-- 局部 ζ 因子 `(1 - u)⁻¹`。 -/
noncomputable def zetaLocal (u : ℂ) : ℂ :=
  (1 - u)⁻¹

/-- 局部 L 因子 `(1 - χ u)⁻¹`。 -/
noncomputable def lLocal (u : ℂ) (χ : ℂ) : ℂ :=
  (1 - χ * u)⁻¹

/-- Dedekind ζ 的局部因子：ζ 因子乘 L 因子。 -/
noncomputable def dedekindLocal (u : ℂ) (χ : ℂ) : ℂ :=
  zetaLocal u * lLocal u χ

/-- 按分裂类型写出的局部因子。 -/
noncomputable def splittingLocalFactor : SplittingType → ℂ → ℂ
  | split, u => (1 - u)⁻¹ * (1 - u)⁻¹
  | inert, u => (1 - u ^ 2)⁻¹
  | ramified, u => (1 - u)⁻¹

/-- 分裂情形：`(1-u)⁻¹(1-u)⁻¹ = (1-u)⁻²`。 -/
theorem dedekindLocal_split (u : ℂ) :
    dedekindLocal u 1 = (1 - u)⁻¹ * (1 - u)⁻¹ := by
  simp [dedekindLocal, lLocal, zetaLocal]

/-- 惰性情形：`(1-u)⁻¹(1+u)⁻¹ = (1-u²)⁻¹`。 -/
theorem dedekindLocal_inert (u : ℂ) :
    dedekindLocal u (-1) = (1 - u ^ 2)⁻¹ := by
  unfold dedekindLocal lLocal zetaLocal
  rw [show (1 - (-1) * u : ℂ) = 1 + u by ring]
  rw [← mul_inv]
  congr 1
  ring

/-- 分歧情形：特征为零，`L` 局部因子为 `1`。 -/
theorem dedekindLocal_ramified (u : ℂ) :
    dedekindLocal u 0 = (1 - u)⁻¹ := by
  simp [dedekindLocal, lLocal, zetaLocal]

/-- 三种分裂类型的局部因子都等于对应的 `ζ · L` 局部因子。 -/
theorem dedekindLocal_eq_splittingLocalFactor (e : SplittingType) (u : ℂ) :
    dedekindLocal u (splittingChi e) = splittingLocalFactor e u := by
  cases e with
  | split => exact dedekindLocal_split u
  | inert => exact dedekindLocal_inert u
  | ramified => exact dedekindLocal_ramified u

/-- 局部因子的形式展开系数：`Σ_{k ≤ m} χ^k`。 -/
noncomputable def localSeries (χ : ℂ) (m : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (m + 1), χ ^ k

/-- `χ = 1` 的系数为 `m + 1`。 -/
theorem localSeries_one (m : ℕ) : localSeries 1 m = (m + 1 : ℂ) := by
  simp [localSeries]

/-- `χ = -1` 的系数按奇偶性取 `1` 或 `0`。 -/
theorem localSeries_neg_one (m : ℕ) :
    localSeries (-1) m = if Even m then 1 else 0 := by
  have hgeom : ∀ n : ℕ, localSeries (-1) n = (1 + (-1 : ℂ) ^ n) / 2 := by
    intro n
    induction n with
    | zero => simp [localSeries]
    | succ n ih =>
        rw [show localSeries (-1) (n + 1) =
          localSeries (-1) n + (-1 : ℂ) ^ (n + 1) by
            simp [localSeries, Finset.sum_range_succ]]
        rw [ih, pow_succ]
        ring
  rw [hgeom]
  rcases Nat.even_or_odd m with hm | hm
  · rw [if_pos hm, hm.neg_one_pow]
    norm_num
  · rw [if_neg (Nat.not_even_iff_odd.mpr hm), hm.neg_one_pow]
    norm_num

/-- `χ = 0` 的系数恒为 `1`。 -/
theorem localSeries_zero : ∀ m : ℕ, localSeries 0 m = 1
  | 0 => by simp [localSeries]
  | m + 1 => by
      rw [show localSeries 0 (m + 1) = localSeries 0 m + (0 : ℂ) ^ (m + 1) by
        simp [localSeries, Finset.sum_range_succ]]
      rw [localSeries_zero m]
      simp

/-- 展开系数等于范数 `p^m` 的整理想个数。 -/
theorem localSeries_matches_idealCount (e : SplittingType) (m : ℕ) :
    localSeries (splittingChi e) m = (idealCount e m : ℂ) := by
  cases e with
  | split =>
      show localSeries 1 m = ((m + 1 : ℕ) : ℂ)
      rw [localSeries_one]
      norm_num
  | inert =>
      show localSeries (-1) m = ((if Even m then 1 else 0 : ℕ) : ℂ)
      rw [localSeries_neg_one]
      by_cases h : Even m <;> simp [h]
  | ramified =>
      show localSeries 0 m = (1 : ℂ)
      rw [localSeries_zero]

/-! ## 有限 Euler 乘积拼装 -/

/-- 有限素集上的局部因子拼装：每个素数的 `ζ` 因子与 `L` 因子相乘。 -/
theorem dedekindEulerProduct {ι : Type*} (s : Finset ι) (u : ι → ℂ)
    (e : ι → SplittingType) :
    ∏ p ∈ s, dedekindLocal (u p) (splittingChi (e p)) =
      (∏ p ∈ s, zetaLocal (u p)) *
        ∏ p ∈ s, lLocal (u p) (splittingChi (e p)) := by
  simp only [dedekindLocal]
  exact Finset.prod_mul_distrib

/-- 有限 Euler 乘积等于按分裂类型写出的局部因子之积。 -/
theorem dedekindEulerProduct_eq {ι : Type*} (s : Finset ι) (u : ι → ℂ)
    (e : ι → SplittingType) :
    ∏ p ∈ s, dedekindLocal (u p) (splittingChi (e p)) =
      ∏ p ∈ s, splittingLocalFactor (e p) (u p) := by
  apply Finset.prod_congr rfl
  intro p _
  exact dedekindLocal_eq_splittingLocalFactor (e p) (u p)

end FormalDerivativeRiemann
