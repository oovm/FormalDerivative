import FormalDerivativeElementary.PolynomialContent
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Data.ZMod.Basic

/-!
# E1 的具体环特化

任意 Dedekind 环上的内容理想乘法律已经覆盖整数、域上多项式环和任意数域整数环。
这里为三类目标环保留直接可调用的声明。
-/

namespace FormalDerivativeElementary

open Polynomial
open scoped NumberField

/-- 整数多项式的内容理想乘法律。 -/
theorem int_contentIdeal_mul_eq_mul (p q : ℤ[X]) :
    (p * q).contentIdeal = p.contentIdeal * q.contentIdeal :=
  contentIdeal_mul_eq_mul p q

/-- 任意域上一元多项式环的内容理想乘法律。 -/
theorem polynomial_contentIdeal_mul_eq_mul {F : Type*} [Field F] (p q : F[X]) :
    (p * q).contentIdeal = p.contentIdeal * q.contentIdeal :=
  contentIdeal_mul_eq_mul p q

/-- 任意数域整数环上的内容理想乘法律。 -/
theorem numberField_contentIdeal_mul_eq_mul (K : Type*) [Field K] [NumberField K]
    (p q : (𝓞 K)[X]) :
    (p * q).contentIdeal = p.contentIdeal * q.contentIdeal :=
  contentIdeal_mul_eq_mul p q

/-! ## 起手的两次独立展开 -/

/-- `F₂[T]` 中的手算多项式 `T + (T+1)X`。 -/
noncomputable def f2ContentWitness : Polynomial (Polynomial (ZMod 2)) :=
  Polynomial.C Polynomial.X + Polynomial.C (Polynomial.X + 1) * Polynomial.X

/-- 特征二下 `(T+(T+1)X)² = T²+(T+1)²X²`，交叉项 `2T(T+1)X` 消失。 -/
theorem f2ContentWitness_sq :
    f2ContentWitness ^ 2 =
      Polynomial.C (Polynomial.X ^ 2) +
        Polynomial.C ((Polynomial.X + 1) ^ 2) * Polynomial.X ^ 2 := by
  rw [f2ContentWitness]
  have h2 : (2 : Polynomial (Polynomial (ZMod 2))) = 0 := CharTwo.two_eq_zero
  calc
    (Polynomial.C Polynomial.X + Polynomial.C (Polynomial.X + 1) * Polynomial.X) ^ 2 =
        Polynomial.C Polynomial.X ^ 2 +
          2 * (Polynomial.C Polynomial.X * Polynomial.C (Polynomial.X + 1)) * Polynomial.X +
          (Polynomial.C (Polynomial.X + 1) * Polynomial.X) ^ 2 := by ring
    _ = Polynomial.C (Polynomial.X ^ 2) +
        Polynomial.C ((Polynomial.X + 1) ^ 2) * Polynomial.X ^ 2 := by
      rw [h2]
      simp only [zero_mul, add_zero]
      rw [mul_pow, ← map_pow]
      have hC : Polynomial.C ((Polynomial.X + 1) ^ 2) =
          (Polynomial.C (Polynomial.X + 1) : Polynomial (Polynomial (ZMod 2))) ^ 2 :=
        map_pow Polynomial.C (Polynomial.X + 1) 2
      rw [hC]

/-- 平方后的一次系数确实为零。 -/
theorem f2ContentWitness_sq_coeff_one : (f2ContentWitness ^ 2).coeff 1 = 0 := by
  rw [f2ContentWitness_sq, Polynomial.coeff_add, Polynomial.coeff_C,
    Polynomial.coeff_C_mul_X_pow]
  norm_num

/-- 平方后的零次系数为 `T²`。 -/
theorem f2ContentWitness_sq_coeff_zero :
    (f2ContentWitness ^ 2).coeff 0 = Polynomial.X ^ 2 := by
  rw [f2ContentWitness_sq, Polynomial.coeff_add, Polynomial.coeff_C,
    Polynomial.coeff_C_mul_X_pow]
  simp

/-- 平方后的二次系数为 `(T+1)²`；它与 `T²` 的公因子仍只有 `1`。 -/
theorem f2ContentWitness_sq_coeff_two :
    (f2ContentWitness ^ 2).coeff 2 = (Polynomial.X + 1) ^ 2 := by
  rw [f2ContentWitness_sq, Polynomial.coeff_add, Polynomial.coeff_C,
    Polynomial.coeff_C_mul_X_pow]
  simp

/-- `T` 与 `T+1` 两个系数都属于内容理想。 -/
theorem f2ContentWitness_coeff_zero_mem :
    Polynomial.X ∈ f2ContentWitness.contentIdeal := by
  have hcoeff : f2ContentWitness.coeff 0 = Polynomial.X := by
    rw [f2ContentWitness, Polynomial.coeff_add, Polynomial.coeff_C,
      Polynomial.coeff_C_mul_X]
    simp
  rw [← hcoeff]
  exact Polynomial.coeff_mem_contentIdeal _ 0

theorem f2ContentWitness_coeff_one_mem :
    Polynomial.X + 1 ∈ f2ContentWitness.contentIdeal := by
  have hcoeff : f2ContentWitness.coeff 1 = Polynomial.X + 1 := by
    rw [f2ContentWitness, Polynomial.coeff_add, Polynomial.coeff_C,
      Polynomial.coeff_C_mul_X]
    simp
  rw [← hcoeff]
  exact Polynomial.coeff_mem_contentIdeal _ 1

/-- `(T,T+1)=⊤`，所以起手式的内容理想为单位理想。 -/
theorem f2ContentWitness_contentIdeal : f2ContentWitness.contentIdeal = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  have hsub := f2ContentWitness.contentIdeal.sub_mem
    f2ContentWitness_coeff_one_mem f2ContentWitness_coeff_zero_mem
  have heq : (Polynomial.X + 1) - Polynomial.X = (1 : Polynomial (ZMod 2)) := by ring
  rwa [heq] at hsub

/-- 手算平方的内容理想也为 `⊤`。 -/
theorem f2ContentWitness_sq_contentIdeal : (f2ContentWitness ^ 2).contentIdeal = ⊤ := by
  rw [pow_two, contentIdeal_mul_eq_mul, f2ContentWitness_contentIdeal]
  simp

/-- 整数手算多项式 `2+3X`。 -/
noncomputable def intContentWitness : Polynomial ℤ :=
  Polynomial.C 2 + Polynomial.C 3 * Polynomial.X

/-- 整数展开为 `4+12X+9X²`，一次项并没有因平方而消失。 -/
theorem intContentWitness_sq :
    intContentWitness ^ 2 = Polynomial.C 4 + Polynomial.C 12 * Polynomial.X +
      Polynomial.C 9 * Polynomial.X ^ 2 := by
  rw [intContentWitness]
  calc
    (Polynomial.C (2 : ℤ) + Polynomial.C (3 : ℤ) * Polynomial.X) ^ 2 =
        Polynomial.C (2 : ℤ) ^ 2 +
          2 * (Polynomial.C (2 : ℤ) * Polynomial.C (3 : ℤ)) * Polynomial.X +
          (Polynomial.C (3 : ℤ) * Polynomial.X) ^ 2 := by ring
    _ = Polynomial.C 4 + Polynomial.C 12 * Polynomial.X +
        Polynomial.C 9 * Polynomial.X ^ 2 := by
      rw [mul_pow, ← map_pow, ← map_mul]
      norm_num

@[simp] theorem intContentWitness_sq_coeff_zero : (intContentWitness ^ 2).coeff 0 = 4 := by
  rw [intContentWitness_sq, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_C, Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow]
  norm_num

@[simp] theorem intContentWitness_sq_coeff_one : (intContentWitness ^ 2).coeff 1 = 12 := by
  rw [intContentWitness_sq, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_C, Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow]
  norm_num

@[simp] theorem intContentWitness_sq_coeff_two : (intContentWitness ^ 2).coeff 2 = 9 := by
  rw [intContentWitness_sq, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_C, Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow]
  norm_num

/-- 三个系数 `4,12,9` 生成单位理想，与 `c(2+3X)=(2,3)=⊤` 的平方一致。 -/
theorem intContentWitness_contentIdeal : intContentWitness.contentIdeal = ⊤ := by
  rw [← Polynomial.isPrimitive_iff_contentIdeal_eq_top]
  exact (by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    have hall : ∀ n, r ∣ intContentWitness.coeff n :=
      (Polynomial.C_dvd_iff_dvd_coeff r intContentWitness).mp hr
    have h2 : r ∣ 2 := by
      simpa [intContentWitness, Polynomial.coeff_C_mul_X] using hall 0
    have h3 : r ∣ 3 := by
      simpa [intContentWitness, Polynomial.coeff_C_mul_X] using hall 1
    have h1 : r ∣ 1 := by
      have h23 := dvd_sub h3 h2
      norm_num at h23
      simpa using h23
    exact isUnit_of_dvd_one h1)

/-- 手算平方的内容理想也是 `⊤`。 -/
theorem intContentWitness_sq_contentIdeal : (intContentWitness ^ 2).contentIdeal = ⊤ := by
  rw [pow_two, int_contentIdeal_mul_eq_mul, intContentWitness_contentIdeal]
  simp

end FormalDerivativeElementary
