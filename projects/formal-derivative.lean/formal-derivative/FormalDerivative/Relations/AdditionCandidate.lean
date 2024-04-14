import FormalDerivative.Relations.AdditiveDefect

/-!
# 加法候选关系（通用合同）

按“真加法”纲领，加法不被预设为函数 `A → A → A`：经典加法是需要解释的表现，
深层机制可能给出部分定义、多值关系或需要附加关系才能表达的对象。

本文件只包含与具体算术对象无关的通用合同：

* `AdditionCandidate A` 是一个带交换性的三元关系 `SumRel a b c`；
* `Functional`、`Total`、`IsZero`、`IsExactZero`、`PreservesRightMul`
  分别记录函数性、完全性、弱零、精确零与乘法作用；
* `IsCompatible S D addB` 记录“关系中的和经 `D` 后成为目标加法的和”；
* `compatibleRelation D addB` 是微分筛选关系，只接受使 `D` 可加的三元组；
* `compatibleRelation_eq_ofAdd_of_injective` 记录无损失恢复的通用条件。

具体算术与多项式实例、恢复定理和反例在 `AdditionCandidateInstances` 中，
本文件不导入任何具体算术模块。

本文件不主张真加法的存在性、唯一性或统一构造。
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

/-- 弱零：`z` 与任何元素 `a` 的和关系中，`a` 本身是一个候选和。

这不足以表达中性元：它不排除同一有序对还有别的候选和。 -/
def IsZero (S : AdditionCandidate A) (z : A) : Prop :=
  ∀ a, S.SumRel z a a

/-- 精确零：`z` 与 `a` 的和存在且唯一为 `a`。 -/
def IsExactZero (S : AdditionCandidate A) (z : A) : Prop :=
  ∀ a c, S.SumRel z a c ↔ c = a

/-- 右乘相容：候选和在同时右乘 `t` 后仍是候选和。 -/
def PreservesRightMul [Mul A] (S : AdditionCandidate A) : Prop :=
  ∀ a b c t, S.SumRel a b c → S.SumRel (a * t) (b * t) (c * t)

/-- 微分相容：关系中的和经 `D` 后成为目标加法 `addB` 的和。 -/
def IsCompatible (S : AdditionCandidate A) (D : A → B) (addB : B → B → B) : Prop :=
  ∀ ⦃a b c⦄, S.SumRel a b c → D c = addB (D a) (D b)

/-- 由映射 `D` 诱导的微分筛选关系：只接受使 `D` 可加的三元组。

这是“形式导数参与刻画加法”的最小筛选器；它本身不声称是函数性的、
完全的或保持乘法的加法结构。 -/
def compatibleRelation (D : A → B) (addB : B → B → B)
    (hcomm : ∀ x y, addB x y = addB y x) : AdditionCandidate A where
  SumRel a b c := D c = addB (D a) (D b)
  sum_comm a b c := by
    rw [hcomm (D a) (D b)]

/-- 筛选关系与 `D` 相容，按定义成立。 -/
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

theorem ofAdd_isExactZero (A : Type*) [AddCommMonoid A] :
    (ofAdd A).IsExactZero 0 := by
  intro a c
  change c = 0 + a ↔ c = a
  rw [zero_add]

theorem ofAdd_preservesRightMul (A : Type*) [CommSemiring A] :
    (ofAdd A).PreservesRightMul := by
  intro a b c t h
  change c * t = a * t + b * t
  rw [h, add_mul]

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

/-- 单射且加法相容的映射给出无损失恢复：诱导候选与经典加法逐点等价。 -/
theorem compatibleRelation_eq_ofAdd_of_injective [AddCommMonoid A]
    (D : A → B) (addB : B → B → B) (hcomm : ∀ x y, addB x y = addB y x)
    (hadd : ∀ a b, D (a + b) = addB (D a) (D b)) (hinj : Function.Injective D)
    (a b c : A) :
    (compatibleRelation D addB hcomm).SumRel a b c ↔ (ofAdd A).SumRel a b c := by
  change D c = addB (D a) (D b) ↔ c = a + b
  rw [← hadd a b, hinj.eq_iff]

end AdditionCandidate

end FormalDerivative
