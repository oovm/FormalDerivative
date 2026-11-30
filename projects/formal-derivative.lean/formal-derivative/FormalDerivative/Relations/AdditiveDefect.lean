import Mathlib.Algebra.Ring.Defs
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# 加法补充

「加法也满足导子律」有三种互不等价的陈述：

1. 数值一阶配平：在某一点上 `D (a + b) = D a + D b`；
2. 有限阶配平：导子的前 `k` 次迭代在同一个点上逐阶可加；
3. 关系理想稳定：`∂ J ⊆ J`。

前两者是对个别数值或有限阶迭代的约束，第三者才使 `D` 可以下降到商环。
这里的“阶”指导子迭代次数，不是同时配平的点数；两个维度不能混用。
-/

namespace FormalDerivative

/-- 加法缺陷：`D (a + b) - D a - D b`。 -/
def additiveDefect {A : Type*} [Add A] [Sub A] (D : A → A) (a b : A) : A :=
  D (a + b) - D a - D b

/-- 一阶数值配平：在一个具体加法等式上导子可加。 -/
def BalancedAt {A : Type*} [Add A] (D : A → A) (a b : A) : Prop :=
  D (a + b) = D a + D b

/-- 有限阶配平：导子的第 `1` 到第 `k + 1` 次迭代在同一个点对上都可加。

参数 `k` 是额外覆盖的导数阶数（`k = 0` 只检查一阶导数），不是同时配平的点的个数。 -/
def BalancedUpTo {A : Type*} [Add A] (D : A → A) (k : ℕ) (a b : A) : Prop :=
  ∀ i ≤ k, Nat.iterate D (i + 1) (a + b) =
    Nat.iterate D (i + 1) a + Nat.iterate D (i + 1) b

/-- 一阶配平等价于加法缺陷为零。 -/
theorem balancedAt_iff_defect_zero {A : Type*} [AddCommGroup A] (D : A → A) (a b : A) :
    BalancedAt D a b ↔ additiveDefect D a b = 0 := by
  unfold BalancedAt additiveDefect
  constructor
  · intro h
    rw [h]
    simp
  · intro h
    have h1 : D (a + b) - D a = D b := sub_eq_zero.mp h
    calc D (a + b) = D (a + b) - D a + D a := (sub_add_cancel _ _).symm
      _ = D b + D a := by rw [h1]
      _ = D a + D b := add_comm _ _

/-- 零阶上限只检查一阶配平。 -/
theorem balancedUpTo_zero_iff {A : Type*} [Add A] (D : A → A) (a b : A) :
    BalancedUpTo D 0 a b ↔ BalancedAt D a b := by
  unfold BalancedUpTo BalancedAt
  constructor
  · intro h
    have h0 := h 0 (Nat.zero_le 0)
    simpa [Function.iterate_one] using h0
  · intro h i hi
    have hi0 : i = 0 := Nat.le_zero.mp hi
    subst hi0
    simpa [Function.iterate_one] using h

/-- 加法导子：满足加法性与 Leibniz 律的自映射。

这里使用自定义谓词而不依赖 mathlib 的 `Derivation` 类型类，是为了让
“读取重数”的权导子与“构造关系理想”的商导子共用同一接口。 -/
structure IsDerivation {A : Type*} [Add A] [Mul A] (D : A → A) : Prop where
  map_add : ∀ a b : A, D (a + b) = D a + D b
  map_mul : ∀ a b : A, D (a * b) = D a * b + a * D b

namespace IsDerivation

section AddMul

variable {A : Type*} [Add A] [Mul A] {D : A → A}

/-- 加法导子自动满足一阶数值配平。 -/
theorem balancedAt (hD : IsDerivation D) (a b : A) : BalancedAt D a b :=
  hD.map_add a b

end AddMul

section Ring

variable {A : Type*} [Ring A] {D : A → A}

/-- 加法导子把零送到零。 -/
theorem map_zero (hD : IsDerivation D) : D 0 = 0 := by
  have h := hD.map_add 0 0
  simp only [zero_add] at h
  have h' : D 0 + D 0 = D 0 + 0 := by simpa using h.symm
  exact add_left_cancel h'

/-- 加法导子保持负元。 -/
theorem map_neg (hD : IsDerivation D) (a : A) : D (-a) = -D a := by
  apply eq_neg_of_add_eq_zero_left
  rw [← hD.map_add, neg_add_cancel, hD.map_zero]

/-- 加法导子保持减法。 -/
theorem map_sub (hD : IsDerivation D) (a b : A) : D (a - b) = D a - D b := by
  rw [sub_eq_add_neg, hD.map_add, hD.map_neg, sub_eq_add_neg]

/-- 加法导子把单位送到零。 -/
theorem map_one (hD : IsDerivation D) : D 1 = 0 := by
  have h := hD.map_mul 1 1
  simp only [mul_one, one_mul] at h
  have h' : D 1 + D 1 = D 1 + 0 := by simpa using h.symm
  exact add_left_cancel h'

/-- 加法导子的迭代在全局仍然可加，因而满足任意有限阶配平。 -/
theorem balancedUpTo (hD : IsDerivation D) (k : ℕ) (a b : A) :
    BalancedUpTo D k a b := by
  unfold BalancedUpTo
  intro i hi
  induction i with
  | zero =>
      simpa [Function.iterate_one] using hD.map_add a b
  | succ i ih =>
      change Nat.iterate D (i + 1 + 1) (a + b) =
        Nat.iterate D (i + 1 + 1) a + Nat.iterate D (i + 1 + 1) b
      rw [Function.iterate_succ_apply' D (i + 1) (a + b),
        Function.iterate_succ_apply' D (i + 1) a,
        Function.iterate_succ_apply' D (i + 1) b,
        ih (Nat.le_of_succ_le hi), hD.map_add]

end Ring

end IsDerivation

end FormalDerivative
