import FormalDerivative.Relations.AdditionCandidate
import FormalDerivative.Algebra.Differentiation
import FormalDerivative.Algebra.PositiveCharacteristic

/-!
# 加法候选的具体实例、恢复定理与反例

本文件是通用合同 `AdditionCandidate` 的下游消费者，导入具体算术与多项式模块：

* 经典加法、多项式求导与整数算术导数作为候选/筛选关系的实例；
* 特征零、正特征与无损失恢复定理；
* 导数筛选关系的三个正式反例：非函数性、不保持右乘、弱零不等于精确零；
* `ℚ[X]` 上经典加法满足全部强合同，作为正向模型。
-/

namespace FormalDerivative

open Polynomial AdditionCandidate

/-- 恒等映射在整数上给出无损失恢复的样例。 -/
theorem int_compatibleRelation_id_eq_ofAdd (a b c : ℤ) :
    (compatibleRelation (id : ℤ → ℤ) (· + ·) (fun x y => add_comm x y)).SumRel a b c ↔
      (ofAdd ℤ).SumRel a b c :=
  compatibleRelation_eq_ofAdd_of_injective id (· + ·)
    (fun x y => add_comm x y) (fun _ _ => rfl) Function.injective_id a b c

/-- 普通多项式求导与通常加法相容。 -/
theorem polynomial_derivative_compatible {R : Type*} [CommRing R] :
    (ofAdd (Polynomial R)).IsCompatible (fun p : Polynomial R => p.derivative) (· + ·) := by
  intro a b c h
  rw [h]
  exact Polynomial.derivative_add

/-- 整数算术导数与通常加法不相容：`(1, 1, 2)` 处缺陷为 `1`。 -/
theorem nat_arithmeticDerivativeRat_not_compatible :
    ¬ (ofAdd ℕ).IsCompatible arithmeticDerivativeRat (· + ·) := by
  intro h
  have h11 := h (a := 1) (b := 1) (c := 2) (by change (2 : ℕ) = 1 + 1; norm_num)
  rw [arithmeticDerivativeRat_two, arithmeticDerivativeRat_one] at h11
  norm_num at h11

/-- 算术导数诱导的候选拒绝经典三元组 `(1, 1, 2)`。 -/
theorem arithmeticDerivative_compatibleRelation_not_classical :
    ¬ (compatibleRelation arithmeticDerivativeRat (· + ·)
        (fun x y => add_comm x y)).SumRel 1 1 2 := by
  intro h
  change arithmeticDerivativeRat 2 =
    arithmeticDerivativeRat 1 + arithmeticDerivativeRat 1 at h
  rw [arithmeticDerivativeRat_two, arithmeticDerivativeRat_one] at h
  norm_num at h

/-- 多项式求导诱导的候选接受所有经典和。 -/
theorem polynomial_derivative_compatibleRelation_classical {R : Type*} [CommRing R]
    (a b : Polynomial R) :
    (compatibleRelation (fun p : Polynomial R => p.derivative) (· + ·)
      (fun x y => add_comm x y)).SumRel a b (a + b) := by
  change (a + b).derivative = a.derivative + b.derivative
  exact Polynomial.derivative_add

/-- 算术导数诱导的候选还接受非经典三元组 `(1, 1, 1)`。

与拒绝 `(1, 1, 2)` 合并可见：诱导关系既不是经典加法，也不是它的简单子关系，
而是“微分相容核”。 -/
theorem arithmeticDerivative_compatibleRelation_one_one_one :
    (compatibleRelation arithmeticDerivativeRat (· + ·)
        (fun x y => add_comm x y)).SumRel 1 1 1 := by
  change arithmeticDerivativeRat 1 =
    arithmeticDerivativeRat 1 + arithmeticDerivativeRat 1
  rw [arithmeticDerivativeRat_one]
  norm_num

/-- 多项式求导诱导的候选是完全的：每个有序对都有相容的和。 -/
theorem polynomial_derivative_compatibleRelation_total {R : Type*} [CommRing R] :
    (compatibleRelation (fun p : Polynomial R => p.derivative) (· + ·)
      (fun x y => add_comm x y)).Total :=
  fun a b => ⟨a + b, polynomial_derivative_compatibleRelation_classical a b⟩

/-- 特征无关的恢复形式：候选和与经典和相差一个导数核元素。

这是“关系恢复”的最一般形状：不假设核的具体形式，只要求差值被导数杀掉。
特征零与正特征的差别随后体现为核对核的不同刻画。 -/
theorem polynomial_compatibleRelation_iff_add_kernel {R : Type*} [CommRing R]
    (a b c : Polynomial R) :
    (compatibleRelation (fun f : Polynomial R => f.derivative) (· + ·)
        (fun x y => add_comm x y)).SumRel a b c ↔
      ∃ d : Polynomial R, d.derivative = 0 ∧ c = a + b + d := by
  constructor
  · intro h
    change c.derivative = a.derivative + b.derivative at h
    refine ⟨c - (a + b), ?_, ?_⟩
    · rw [Polynomial.derivative_sub, Polynomial.derivative_add, h, sub_self]
    · abel
  · rintro ⟨d, hd, rfl⟩
    change (a + b + d).derivative = a.derivative + b.derivative
    rw [Polynomial.derivative_add, Polynomial.derivative_add, hd, add_zero]

/-- 特征零下，多项式求导诱导的候选恰好恢复通常加法，允许相差一个常数项。

这是第一条“关系恢复”定理：候选的和与经典和之间的差别被精确刻画为
导数核（常数多项式），而不是被隐式忽略。 -/
theorem polynomial_compatibleRelation_iff_add_C {K : Type*} [Field K] [CharZero K]
    (a b c : Polynomial K) :
    (compatibleRelation (fun f : Polynomial K => f.derivative) (· + ·)
        (fun x y => add_comm x y)).SumRel a b c ↔
      ∃ r : K, c = a + b + Polynomial.C r := by
  rw [polynomial_compatibleRelation_iff_add_kernel]
  constructor
  · rintro ⟨d, hd, rfl⟩
    refine ⟨d.coeff 0, ?_⟩
    rw [Polynomial.eq_C_of_derivative_eq_zero hd]
    simp
  · rintro ⟨r, rfl⟩
    exact ⟨Polynomial.C r, Polynomial.derivative_C, rfl⟩

/-- 正特征下，同一候选恢复通常加法时允许相差一个 `p` 次展开。

与 `polynomial_compatibleRelation_iff_add_C` 对照：恢复损失从常数多项式
变成不可分的 `p` 次幂结构，正是正特征零导数刻画。 -/
theorem polynomial_compatibleRelation_iff_expand_charP {K : Type*} [Field K] (p : ℕ)
    [CharP K p] [Fact p.Prime] (a b c : Polynomial K) :
    (compatibleRelation (fun f : Polynomial K => f.derivative) (· + ·)
        (fun x y => add_comm x y)).SumRel a b c ↔
      ∃ g : Polynomial K, c - (a + b) = Polynomial.expand K p g := by
  rw [polynomial_compatibleRelation_iff_add_kernel]
  constructor
  · rintro ⟨d, hd, rfl⟩
    have hsub : a + b + d - (a + b) = d := by abel
    rw [hsub]
    exact (polynomial_derivative_eq_zero_iff_expand p d).mp hd
  · rintro ⟨g, hg⟩
    refine ⟨Polynomial.expand K p g, ?_, ?_⟩
    · exact (polynomial_derivative_eq_zero_iff_expand p _).mpr ⟨g, rfl⟩
    · rw [← hg]
      abel

/-- 精确恢复：特征零下，导数相同且常数项相同当且仅当多项式相等。 -/
theorem polynomial_derivative_eval_zero_iff {K : Type*} [Field K] [CharZero K]
    (a b c : Polynomial K) :
    c.derivative = a.derivative + b.derivative ∧
        c.eval 0 = a.eval 0 + b.eval 0 ↔ c = a + b := by
  constructor
  · rintro ⟨hd, h0⟩
    have h0' : c.coeff 0 = a.coeff 0 + b.coeff 0 := by
      simpa [Polynomial.eval, Polynomial.eval₂_at_zero] using h0
    have hder : (c - (a + b)).derivative = 0 := by
      rw [Polynomial.derivative_sub, Polynomial.derivative_add, hd, sub_self]
    have hC := Polynomial.eq_C_of_derivative_eq_zero hder
    have hcoeff : (c - (a + b)).coeff 0 = 0 := by
      rw [Polynomial.coeff_sub, Polynomial.coeff_add, h0', sub_self]
    have hzero : c - (a + b) = 0 := by
      rw [hC, hcoeff, Polynomial.C_0]
    exact sub_eq_zero.mp hzero
  · rintro rfl
    exact ⟨by simp, by simp⟩

/-- 候选语言下的精确恢复：相容关系加上常数项条件恰好刻画经典加法。

这是验收报告“精确加法恢复”目标的形式版本：候选取值条件补上丢失的常数信息后，
与目标域的通常加法完全等价。 -/
theorem polynomial_compatibleRelation_and_const_iff_eq {K : Type*} [Field K] [CharZero K]
    (a b c : Polynomial K) :
    (compatibleRelation (fun f : Polynomial K => f.derivative) (· + ·)
          (fun x y => add_comm x y)).SumRel a b c ∧
        c.eval 0 = a.eval 0 + b.eval 0 ↔ c = a + b := by
  change c.derivative = a.derivative + b.derivative ∧
      c.eval 0 = a.eval 0 + b.eval 0 ↔ c = a + b
  exact polynomial_derivative_eval_zero_iff a b c

/-- 整数侧诱导候选不是函数性的：`(2, 1)` 同时有和 `2` 与 `3`。

这给出恢复失败的最强形式：不仅经典三元组可能被拒绝，同一个有序对还可能有
多个候选和。原因是所有素数在标准算术导数下都取值 `1`，素因子身份被丢失。 -/
theorem arithmeticDerivative_compatibleRelation_not_functional :
    ¬ (compatibleRelation arithmeticDerivativeRat (· + ·)
        (fun x y => add_comm x y)).Functional := by
  intro hf
  have h2 : (compatibleRelation arithmeticDerivativeRat (· + ·)
      (fun x y => add_comm x y)).SumRel 2 1 2 := by
    change arithmeticDerivativeRat 2 =
      arithmeticDerivativeRat 2 + arithmeticDerivativeRat 1
    rw [arithmeticDerivativeRat_one]
    ring
  have h3 : (compatibleRelation arithmeticDerivativeRat (· + ·)
      (fun x y => add_comm x y)).SumRel 2 1 3 := by
    change arithmeticDerivativeRat 3 =
      arithmeticDerivativeRat 2 + arithmeticDerivativeRat 1
    rw [arithmeticDerivativeRat_prime Nat.prime_three,
      arithmeticDerivativeRat_two, arithmeticDerivativeRat_one]
    norm_num
  have h := hf 2 1 2 3 h2 h3
  norm_num at h

/-- 经典加法在 `ℚ[X]` 上满足强合同：函数性、完全性、精确零与右乘相容。 -/
theorem polynomial_ofAdd_satisfies_contract :
    (ofAdd (Polynomial ℚ)).Functional ∧ (ofAdd (Polynomial ℚ)).Total ∧
      (ofAdd (Polynomial ℚ)).IsExactZero 0 ∧
        (ofAdd (Polynomial ℚ)).PreservesRightMul :=
  ⟨ofAdd_functional _, ofAdd_total _, ofAdd_isExactZero _,
    ofAdd_preservesRightMul _⟩

/-- 导数筛选关系在 `ℚ[X]` 上非函数性：`(0, 0)` 同时有和 `0` 与 `1`。 -/
theorem polynomial_compatibleRelation_not_functional :
    ¬ (compatibleRelation (fun f : Polynomial ℚ => f.derivative) (· + ·)
        (fun x y => add_comm x y)).Functional := by
  intro hf
  have h0 : (compatibleRelation (fun f : Polynomial ℚ => f.derivative) (· + ·)
      (fun x y => add_comm x y)).SumRel 0 0 0 := by
    change (0 : Polynomial ℚ).derivative =
      (0 : Polynomial ℚ).derivative + (0 : Polynomial ℚ).derivative
    simp
  have h1 : (compatibleRelation (fun f : Polynomial ℚ => f.derivative) (· + ·)
      (fun x y => add_comm x y)).SumRel 0 0 1 := by
    change (1 : Polynomial ℚ).derivative =
      (0 : Polynomial ℚ).derivative + (0 : Polynomial ℚ).derivative
    simp
  have h := hf 0 0 0 1 h0 h1
  have hc := congrArg (fun p : Polynomial ℚ => p.coeff 0) h
  norm_num at hc

/-- 导数筛选关系不保持右乘：`S(0,0,1)` 成立，但乘以 `X` 后不成立。 -/
theorem polynomial_compatibleRelation_not_preservesRightMul :
    ¬ (compatibleRelation (fun f : Polynomial ℚ => f.derivative) (· + ·)
        (fun x y => add_comm x y)).PreservesRightMul := by
  intro h
  have h0 : (compatibleRelation (fun f : Polynomial ℚ => f.derivative) (· + ·)
      (fun x y => add_comm x y)).SumRel 0 0 1 := by
    change (1 : Polynomial ℚ).derivative =
      (0 : Polynomial ℚ).derivative + (0 : Polynomial ℚ).derivative
    simp
  have hX : (compatibleRelation (fun f : Polynomial ℚ => f.derivative) (· + ·)
      (fun x y => add_comm x y)).SumRel 0 0 X := by
    simpa using h 0 0 1 X h0
  change X.derivative = (0 : Polynomial ℚ).derivative +
    (0 : Polynomial ℚ).derivative at hX
  rw [Polynomial.derivative_X, Polynomial.derivative_zero] at hX
  norm_num at hX

/-- 导数筛选关系满足弱零，但不满足精确零。 -/
theorem polynomial_compatibleRelation_isZero_not_exact :
    (compatibleRelation (fun f : Polynomial ℚ => f.derivative) (· + ·)
        (fun x y => add_comm x y)).IsZero 0 ∧
      ¬ (compatibleRelation (fun f : Polynomial ℚ => f.derivative) (· + ·)
        (fun x y => add_comm x y)).IsExactZero 0 := by
  constructor
  · intro a
    change a.derivative = (0 : Polynomial ℚ).derivative + a.derivative
    rw [Polynomial.derivative_zero, zero_add]
  · intro h
    have hS : (compatibleRelation (fun f : Polynomial ℚ => f.derivative) (· + ·)
        (fun x y => add_comm x y)).SumRel 0 0 1 := by
      change (1 : Polynomial ℚ).derivative =
        (0 : Polynomial ℚ).derivative + (0 : Polynomial ℚ).derivative
      simp
    have hc := (h 0 1).mp hS
    have hcoeff := congrArg (fun p : Polynomial ℚ => p.coeff 0) hc
    norm_num at hcoeff

end FormalDerivative
