import FormalDerivative.Relations.AdditiveDefect
import FormalDerivative.Algebra.Differentiation

/-!
# 加法候选关系

按“真加法”纲领，加法不被预设为函数 `A → A → A`：经典加法是需要解释的表现，
深层机制可能给出部分定义、多值关系或需要附加关系才能表达的对象。

本文件给出第一版关系式接口：

* `AdditionCandidate A` 是一个带交换性的三元关系 `SumRel a b c`；
* `Functional`、`Total`、`IsZero` 分别记录“至多一个和”“至少一个和”“单位元”；
* `IsCompatible S D addB` 记录“关系中的和经 `D` 后成为目标加法的和”，
  即形式导数参与刻画加法候选的相容性；
* `compatibleRelation D addB` 是由 `D` 诱导的候选，只接受使 `D` 可加的三元组，
  使“形式导数参与刻画加法”成为可检查的对象。

本文件不主张真加法的存在性、唯一性或统一构造；经典加法只作为满足函数性与
完全性的实例出现，算术导数与经典自然数加法的不相容性作为反面证据记录。
-/

namespace FormalDerivative

/-- 加法候选：三元关系 `SumRel a b c` 表示“`c` 是 `a` 与 `b` 的一个和”。

关系形式允许部分定义、多值情形与后续附加关系；经典加法是满足
`Functional` 与 `Total` 的特例。 -/
structure AdditionCandidate (A : Type*) where
  /-- `SumRel a b c`：`c` 是 `a` 与 `b` 的一个和。 -/
  SumRel : A → A → A → Prop
  /-- 交换两个加项不改变和关系。 -/
  sum_comm : ∀ a b c, SumRel a b c ↔ SumRel b a c

namespace AdditionCandidate

variable {A B : Type*}

/-- 每个有序对至多有一个和。 -/
def Functional (S : AdditionCandidate A) : Prop :=
  ∀ a b c d, S.SumRel a b c → S.SumRel a b d → c = d

/-- 每个有序对至少有一个和。 -/
def Total (S : AdditionCandidate A) : Prop :=
  ∀ a b, ∃ c, S.SumRel a b c

/-- `z` 是加法单位：`z` 与任何元素的和关系给出该元素。 -/
def IsZero (S : AdditionCandidate A) (z : A) : Prop :=
  ∀ a, S.SumRel z a a

/-- 微分相容：关系中的和经 `D` 后成为目标加法 `addB` 的和。 -/
def IsCompatible (S : AdditionCandidate A) (D : A → B) (addB : B → B → B) : Prop :=
  ∀ ⦃a b c⦄, S.SumRel a b c → D c = addB (D a) (D b)

/-- 由映射 `D` 诱导的相容加法候选：只接受使 `D` 可加的三元组。

这是“形式导数参与刻画加法”的最小实现：候选由 `D` 决定，
经典和若不在其中就被排除。候选无需是函数性的，也无需完全。 -/
def compatibleRelation (D : A → B) (addB : B → B → B)
    (hcomm : ∀ x y, addB x y = addB y x) : AdditionCandidate A where
  SumRel a b c := D c = addB (D a) (D b)
  sum_comm a b c := by
    rw [hcomm (D a) (D b)]

/-- 诱导候选与 `D` 相容，按定义成立。 -/
theorem compatibleRelation_isCompatible (D : A → B) (addB : B → B → B)
    (hcomm : ∀ x y, addB x y = addB y x) :
    (compatibleRelation D addB hcomm).IsCompatible D addB :=
  fun _ _ _ h => h

/-- 任何交换加法结构都给出函数性加法候选 `c = a + b`。 -/
def ofAdd (A : Type*) [AddCommMonoid A] : AdditionCandidate A where
  SumRel a b c := c = a + b
  sum_comm a b c := by
    constructor
    · intro h
      rwa [add_comm a b] at h
    · intro h
      rwa [add_comm b a] at h

@[simp]
theorem ofAdd_sumRel (A : Type*) [AddCommMonoid A] {a b c : A} :
    (ofAdd A).SumRel a b c ↔ c = a + b := Iff.rfl

theorem ofAdd_functional (A : Type*) [AddCommMonoid A] : (ofAdd A).Functional := by
  intro a b c d hc hd
  exact hc.trans hd.symm

theorem ofAdd_total (A : Type*) [AddCommMonoid A] : (ofAdd A).Total :=
  fun a b => ⟨a + b, rfl⟩

theorem ofAdd_isZero (A : Type*) [AddCommMonoid A] : (ofAdd A).IsZero 0 := by
  intro a
  change a = 0 + a
  rw [zero_add]

/-- 与通常加法相容等价于在每一点一阶配平。 -/
theorem ofAdd_isCompatible_iff [AddCommMonoid A] (D : A → B) (addB : B → B → B) :
    (ofAdd A).IsCompatible D addB ↔ ∀ a b, D (a + b) = addB (D a) (D b) := by
  constructor
  · intro h a b
    exact h (a := a) (b := b) (c := a + b) rfl
  · intro h a b c hc
    rw [hc]
    exact h a b

/-- 与通常加法相容等价于所有点对上一阶配平（`BalancedAt`）。 -/
theorem ofAdd_isCompatible_iff_balancedAt [AddCommMonoid A] (D : A → A) :
    (ofAdd A).IsCompatible D (· + ·) ↔ ∀ a b, BalancedAt D a b := by
  simpa only [BalancedAt] using ofAdd_isCompatible_iff (A := A) D (· + ·)

end AdditionCandidate

open AdditionCandidate in
/-- 普通多项式求导与通常加法相容。 -/
theorem polynomial_derivative_compatible {R : Type*} [CommRing R] :
    (ofAdd (Polynomial R)).IsCompatible (fun p : Polynomial R => p.derivative) (· + ·) := by
  intro a b c h
  rw [h]
  exact Polynomial.derivative_add

open AdditionCandidate in
/-- 整数算术导数与通常加法不相容：`(1, 1, 2)` 处缺陷为 `1`。 -/
theorem nat_arithmeticDerivativeRat_not_compatible :
    ¬ (ofAdd ℕ).IsCompatible arithmeticDerivativeRat (· + ·) := by
  intro h
  have h11 := h (a := 1) (b := 1) (c := 2) (by change (2 : ℕ) = 1 + 1; norm_num)
  rw [arithmeticDerivativeRat_two, arithmeticDerivativeRat_one] at h11
  norm_num at h11

open AdditionCandidate in
/-- 算术导数诱导的候选拒绝经典三元组 `(1, 1, 2)`。 -/
theorem arithmeticDerivative_compatibleRelation_not_classical :
    ¬ (compatibleRelation arithmeticDerivativeRat (· + ·)
        (fun x y => add_comm x y)).SumRel 1 1 2 := by
  intro h
  change arithmeticDerivativeRat 2 =
    arithmeticDerivativeRat 1 + arithmeticDerivativeRat 1 at h
  rw [arithmeticDerivativeRat_two, arithmeticDerivativeRat_one] at h
  norm_num at h

open AdditionCandidate in
/-- 多项式求导诱导的候选接受所有经典和。 -/
theorem polynomial_derivative_compatibleRelation_classical {R : Type*} [CommRing R]
    (a b : Polynomial R) :
    (compatibleRelation (fun p : Polynomial R => p.derivative) (· + ·)
      (fun x y => add_comm x y)).SumRel a b (a + b) := by
  change (a + b).derivative = a.derivative + b.derivative
  exact Polynomial.derivative_add

open AdditionCandidate in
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

open AdditionCandidate in
/-- 多项式求导诱导的候选是完全的：每个有序对都有相容的和。 -/
theorem polynomial_derivative_compatibleRelation_total {R : Type*} [CommRing R] :
    (compatibleRelation (fun p : Polynomial R => p.derivative) (· + ·)
      (fun x y => add_comm x y)).Total :=
  fun a b => ⟨a + b, polynomial_derivative_compatibleRelation_classical a b⟩

end FormalDerivative
