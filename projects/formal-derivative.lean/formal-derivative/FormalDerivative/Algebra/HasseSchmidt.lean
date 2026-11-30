import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

import FormalDerivative.Algebra.Iteration
import FormalDerivative.Relations.AdditiveDefect

/-!
# Hasse–Schmidt 层

以幺半群代数上的乘法幂级数映射为入口：零阶为恒等映射，各阶满足乘积公式。
本文件只固定通用合同并证明一阶部分是加法导子；完整迭代 Hasse–Schmidt 结构
与除以阶乘的表达需要额外假设，另列定理。
-/

namespace FormalDerivative

/-- 交换环上的 Hasse–Schmidt 结构：各阶映射满足乘积公式。 -/
structure HasseSchmidt (A : Type*) [CommRing A] where
  toFun : ℕ → A → A
  zero_apply : ∀ a : A, toFun 0 a = a
  add_apply : ∀ n : ℕ, ∀ a b : A, toFun n (a + b) = toFun n a + toFun n b
  mul_apply : ∀ n : ℕ, ∀ a b : A,
    toFun n (a * b) = ∑ i ∈ Finset.range (n + 1), toFun i a * toFun (n - i) b

namespace HasseSchmidt

variable {A : Type*} [CommRing A] (H : HasseSchmidt A)

/-- 一阶部分是加法导子。 -/
theorem isDerivation_one : IsDerivation (H.toFun 1) where
  map_add a b := H.add_apply 1 a b
  map_mul a b := by
    rw [H.mul_apply 1 a b]
    simp [Finset.sum_range_succ, H.zero_apply, mul_comm, mul_assoc, add_comm]

/-- 零阶映射把单位送到单位。 -/
@[simp]
theorem zero_apply_one : H.toFun 0 (1 : A) = 1 :=
  H.zero_apply 1

end HasseSchmidt

/-! ## 除以阶乘的迭代 Hasse–Schmidt 结构

在特征零域系数上，`(1/n!) ∂^n` 给出幺半群代数上的 Hasse–Schmidt 结构。
除以阶乘需要阶乘可逆，因此这里只对特征零域陈述；一般交换环不适用。
-/

/-- 阶乘系数的基本恒等式：`C(n,i) / n! = 1 / (i! (n-i)!)`。 -/
theorem factorial_inv_mul_choose {K : Type*} [Field K] [CharZero K]
    {n i : ℕ} (hi : i ≤ n) :
    (n.factorial : K)⁻¹ * (n.choose i : K) =
      (i.factorial : K)⁻¹ * ((n - i).factorial : K)⁻¹ := by
  have hnat := Nat.choose_mul_factorial_mul_factorial hi
  have hK : (n.choose i : K) * (i.factorial : K) * ((n - i).factorial : K) =
      (n.factorial : K) := by
    exact_mod_cast hnat
  have hni : (n.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hfi : (i.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  have hfni : ((n - i).factorial : K) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (n - i)
  field_simp
  exact hK

/-- 二项式展开的阶乘归一形式。 -/
theorem factorial_inv_mul_add_pow {K : Type*} [Field K] [CharZero K]
    (x y : K) (n : ℕ) :
    (n.factorial : K)⁻¹ * (x + y) ^ n =
      ∑ i ∈ Finset.range (n + 1),
        (i.factorial : K)⁻¹ * x ^ i * (((n - i).factorial : K)⁻¹ * y ^ (n - i)) := by
  rw [add_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hcoef := factorial_inv_mul_choose (K := K) hi'
  rw [show (n.factorial : K)⁻¹ * (x ^ i * y ^ (n - i) * (n.choose i : K))
      = ((n.factorial : K)⁻¹ * (n.choose i : K)) * (x ^ i * y ^ (n - i)) by ring]
  rw [hcoef]
  ring

/-- 同一基向量上的系数可以合并。 -/
theorem sum_single {K M : Type*} [Semiring K] [Monoid M] {ι : Type*} (m : M)
    (s : Finset ι) (c : ι → K) :
    ∑ i ∈ s, MonoidAlgebra.single m (c i) = MonoidAlgebra.single m (∑ i ∈ s, c i) :=
  (map_sum (MonoidAlgebra.singleAddHom m) c s).symm

/-- 除以阶乘的权导子：`(1/n!) ∂_w^n`。 -/
noncomputable def dividedWeightedDerivation {K M : Type*} [Field K] [Monoid M]
    (w : M → K) (n : ℕ) : WeightedEnd K M :=
  ((n.factorial : K)⁻¹) • weightedDerivationIter w n

/-- 除以阶乘的权导子在基向量上的取值。 -/
theorem dividedWeightedDerivation_single {K M : Type*} [Field K] [Monoid M]
    (w : M → K) (n : ℕ) (m : M) (r : K) :
    dividedWeightedDerivation w n (MonoidAlgebra.single m r) =
      MonoidAlgebra.single m (((n.factorial : K)⁻¹) * (r * (w m) ^ n)) := by
  simp [dividedWeightedDerivation, weightedDerivationIter_single, MonoidAlgebra.smul_single,
    smul_eq_mul]

/-- 除以阶乘的权导子满足高阶乘积公式。 -/
theorem dividedWeightedDerivation_mul {K M : Type*} [Field K] [CharZero K] [CommMonoid M]
    (w : M → K) (hw : ∀ a b : M, w (a * b) = w a + w b) (n : ℕ)
    (a b : MonoidAlgebra K M) :
    dividedWeightedDerivation w n (a * b) =
      ∑ i ∈ Finset.range (n + 1),
        dividedWeightedDerivation w i a * dividedWeightedDerivation w (n - i) b := by
  revert b
  induction a using MonoidAlgebra.induction_on with
  | of m =>
      intro b
      induction b using MonoidAlgebra.induction_on with
      | of m' =>
          simp only [MonoidAlgebra.of_apply, dividedWeightedDerivation_single,
            MonoidAlgebra.single_mul_single, one_mul]
          rw [hw m m', sum_single]
          congr 1
          simpa using factorial_inv_mul_add_pow (w m) (w m') n
      | add b₁ b₂ ih₁ ih₂ =>
          rw [mul_add, map_add, ih₁, ih₂]
          simp only [map_add, mul_add, Finset.sum_add_distrib]
      | smul r b ih =>
          rw [mul_smul_comm, map_smul, ih]
          simp only [map_smul, mul_smul_comm, Finset.smul_sum]
  | add a₁ a₂ ih₁ ih₂ =>
      intro b
      rw [add_mul, map_add, ih₁ b, ih₂ b]
      simp only [map_add, add_mul, Finset.sum_add_distrib]
  | smul r a ih =>
      intro b
      rw [smul_mul_assoc, map_smul, ih b]
      simp only [map_smul, smul_mul_assoc, Finset.smul_sum]

/-- 由权导子构造的除以阶乘 Hasse–Schmidt 结构。 -/
noncomputable def dividedHasseSchmidt {K M : Type*} [Field K] [CharZero K] [CommMonoid M]
    (w : M → K) (hw : ∀ a b : M, w (a * b) = w a + w b) :
    HasseSchmidt (MonoidAlgebra K M) where
  toFun := fun n a => dividedWeightedDerivation w n a
  zero_apply a := by
    simp [dividedWeightedDerivation, weightedDerivationIter]
  add_apply n a b := map_add _ a b
  mul_apply n a b := dividedWeightedDerivation_mul w hw n a b

/-- 该结构的一阶部分就是原来的权导子。 -/
theorem dividedHasseSchmidt_one {K M : Type*} [Field K] [CharZero K] [CommMonoid M]
    (w : M → K) (hw : ∀ a b : M, w (a * b) = w a + w b)
    (a : MonoidAlgebra K M) :
    (dividedHasseSchmidt w hw).toFun 1 a = weightedDerivation w a := by
  simp [dividedHasseSchmidt, dividedWeightedDerivation, weightedDerivationIter]

/-! ## 整数系数下的整性代价

除以阶乘需要 `n!` 可逆。特征零域上总是可行；整数系数下只有 `n = 0, 1` 时
`n! = 1`，从 `n ≥ 2` 起没有整性提升。下面用权重为 `1` 的基向量给出精确的
不存在性陈述。
-/

/-- 整数系数下 `n ≥ 2` 时不存在整性提升的除以阶乘算子。 -/
theorem no_integral_divided_power (w : Multiplicative ℕ → ℤ)
    (hw : w (Multiplicative.ofAdd 1) = 1) (n : ℕ) (hn : 2 ≤ n) :
    ¬ ∃ T : WeightedEnd ℤ (Multiplicative ℕ),
      (n.factorial : ℤ) • T (MonoidAlgebra.single (Multiplicative.ofAdd 1) (1 : ℤ)) =
        weightedDerivationIter w n (MonoidAlgebra.single (Multiplicative.ofAdd 1) (1 : ℤ)) := by
  rintro ⟨T, hT⟩
  rw [weightedDerivationIter_single, hw, one_pow, mul_one] at hT
  have hcoeff := congrArg (fun f : MonoidAlgebra ℤ (Multiplicative ℕ) =>
    f.coeff (Multiplicative.ofAdd 1)) hT
  rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, MonoidAlgebra.coeff_single,
    Finsupp.single_eq_same, smul_eq_mul] at hcoeff
  have hdvd : (n.factorial : ℤ) ∣ 1 := ⟨_, hcoeff.symm⟩
  have hle : (n.factorial : ℤ) ≤ 1 := Int.le_of_dvd (by norm_num) hdvd
  have h2 : (2 : ℤ) ≤ (n.factorial : ℤ) := by
    have := Nat.factorial_le hn
    exact_mod_cast this
  linarith

/-- 整数系数下存在整性提升当且仅当 `n ≤ 1`。 -/
theorem exists_integral_divided_power_iff (w : Multiplicative ℕ → ℤ)
    (hw : w (Multiplicative.ofAdd 1) = 1) (n : ℕ) :
    (∃ T : WeightedEnd ℤ (Multiplicative ℕ),
      (n.factorial : ℤ) • T (MonoidAlgebra.single (Multiplicative.ofAdd 1) (1 : ℤ)) =
        weightedDerivationIter w n (MonoidAlgebra.single (Multiplicative.ofAdd 1) (1 : ℤ))) ↔
      n ≤ 1 := by
  constructor
  · intro h
    rcases Nat.lt_or_ge n 2 with hn | hn
    · omega
    · exact absurd h (no_integral_divided_power w hw n hn)
  · intro hn
    rcases n with _ | _ | k
    · exact ⟨weightedDerivationIter w 0, by simp⟩
    · exact ⟨weightedDerivation w, by simp [weightedDerivationIter]⟩
    · omega

end FormalDerivative
