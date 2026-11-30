import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.TypeTags.Basic

/-!
# 广义对数形式映射

交换乘法幺半群 `M` 到交换加法幺半群 `A` 的对数形式映射 `ℓ`，
即满足 `ℓ (a * b) = ℓ a + ℓ b` 的映射。

实现上复用 mathlib 的乘加同态 `M →* Multiplicative A`；`A` 用加法记号书写，
与 `Multiplicative` 乘法记号之间的换算是 mathlib 既有机制。

`ℓ` 是主要对象：整数乘法导数、素数赋值、Euler 导子、多项式偏导都是它的特化或对照，
彼此不等价。
-/

namespace FormalDerivative

/-- 交换乘法幺半群 `M` 到交换加法幺半群 `A` 的广义对数形式映射。

`ℓ : LogMap M A` 满足 `ℓ (a * b) = ℓ a * ℓ b`（右侧为 `A` 加法的乘法记号形式）。 -/
abbrev LogMap (M : Type*) (A : Type*) [Monoid M] [AddCommMonoid A] : Type _ :=
  M →* Multiplicative A

/-- 对数形式映射的乘法加性，用 `Multiplicative` 乘法记号陈述。 -/
theorem LogMap.map_mul' {M A : Type*} [Monoid M] [AddCommMonoid A]
    (ℓ : LogMap M A) (a b : M) : ℓ (a * b) = ℓ a * ℓ b :=
  map_mul ℓ a b

/-- 对数形式映射的加法形式：`ℓ (a * b)` 等于 `ℓ a` 与 `ℓ b` 之和。 -/
theorem LogMap.map_mul_add {M A : Type*} [Monoid M] [AddCommMonoid A]
    (ℓ : LogMap M A) (a b : M) :
    Multiplicative.toAdd (ℓ (a * b)) = Multiplicative.toAdd (ℓ a) + Multiplicative.toAdd (ℓ b) := by
  rw [LogMap.map_mul']
  rfl

/-- 单位元处的取值。 -/
theorem LogMap.map_one' {M A : Type*} [Monoid M] [AddCommMonoid A]
    (ℓ : LogMap M A) : ℓ 1 = 1 :=
  map_one ℓ

/-- 幂的加性：`ℓ (a ^ n) = ℓ a ^ n`。 -/
theorem LogMap.map_pow' {M A : Type*} [Monoid M] [AddCommMonoid A]
    (ℓ : LogMap M A) (a : M) (n : ℕ) : ℓ (a ^ n) = ℓ a ^ n :=
  map_pow ℓ a n

/-- 两个对数形式映射相等，当且仅当在全部点上取值相等。 -/
theorem LogMap.ext_iff {M A : Type*} [Monoid M] [AddCommMonoid A]
    {ℓ₁ ℓ₂ : LogMap M A} : ℓ₁ = ℓ₂ ↔ ∀ a, ℓ₁ a = ℓ₂ a :=
  MonoidHom.ext_iff

end FormalDerivative
