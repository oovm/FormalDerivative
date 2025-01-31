import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.ZMod.Basic

/-!
# 特征三：立方分解与导数类

`F₃[T]` 固定和问题里，导数真正固定的量可以写清：

* 每个 `P : (ZMod 3)[X]` 都有立方分解 `P = A ^ 3 + X * B ^ 3 + X ^ 2 * C ^ 3`；
* 在这个分解下 `P′ = B ^ 3 - X * C ^ 3`，所以固定 `B, C` 就固定了 `P′`；
* 固定 `B, C` 时 `A ↦ P` 单射，这就是“固定导数类”的自由度记账；
* `F = H ^ 3` 时 `(F - P)′ = -P′`，两端临界点集合重合。

本模块只做代数部分。计数结论 `R(F) > 0` 需要素数分布输入，不在此模块中。
-/

namespace FormalDerivativeParity

open Polynomial

section DerivativeFormula

variable {R : Type*} [CommRing R] [CharP R 3]

/-- 特征三：三次数乘的导数为零。 -/
theorem derivative_cube (A : R[X]) : derivative (A ^ 3) = 0 := by
  rw [derivative_pow]
  have h3 : (3 : R) = 0 := CharP.cast_eq_zero R 3
  simp [h3]

/-- `X * B ^ 3` 的导数是 `B ^ 3`。 -/
theorem derivative_X_mul_cube (B : R[X]) : derivative (X * B ^ 3) = B ^ 3 := by
  rw [derivative_mul, derivative_X, derivative_cube]
  ring

/-- `X ^ 2 * D ^ 3` 的导数是 `-(X * D ^ 3)`。 -/
theorem derivative_X_sq_mul_cube (D : R[X]) :
    derivative (X ^ 2 * D ^ 3) = -(X * D ^ 3) := by
  rw [derivative_mul, derivative_X_pow, derivative_cube]
  have hone : (((2 : ℕ) : R)) + 1 = 0 := by
    have h3 : (((3 : ℕ) : R)) = 0 := CharP.cast_eq_zero R 3
    calc (((2 : ℕ) : R)) + 1 = (((3 : ℕ) : R)) := by norm_num
      _ = 0 := h3
  have h2 : Polynomial.C (((2 : ℕ) : R)) = -1 := by
    have h2' : (((2 : ℕ) : R)) = -1 := by
      rw [eq_neg_iff_add_eq_zero]
      exact hone
    rw [h2', map_neg, Polynomial.C_1]
  rw [h2]
  ring

/-- 立方分解下的导数公式：`P = A³ + X B³ + X² C³` 时 `P′ = B³ − X C³`。 -/
theorem derivative_of_cube_decomposition {P A B C : R[X]}
    (h : P = A ^ 3 + X * B ^ 3 + X ^ 2 * C ^ 3) :
    derivative P = B ^ 3 - X * C ^ 3 := by
  rw [h, derivative_add, derivative_add, derivative_cube, derivative_X_mul_cube,
    derivative_X_sq_mul_cube]
  ring

/-- `F = H³` 时，两端的导数互为相反数：`(H³ − P)′ = −P′`。 -/
theorem derivative_cube_target (H P : R[X]) :
    derivative (H ^ 3 - P) = -derivative P := by
  rw [derivative_sub, derivative_cube]
  ring

end DerivativeFormula

section CubeDecomposition

instance fact_prime_three : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- `ZMod 3` 中每个元素满足 `a ^ 3 = a`。 -/
theorem zmod3_cube (a : ZMod 3) : a ^ 3 = a := by
  revert a
  decide

/-- 特征三的加法 Frobenius：和的立方等于立方之和。 -/
theorem add_cube {R : Type*} [CommRing R] [CharP R 3] (x y : R[X]) :
    (x + y) ^ 3 = x ^ 3 + y ^ 3 := by
  rw [add_pow_char]

/-- 每个 `P : (ZMod 3)[X]` 都有立方分解 `P = A³ + X B³ + X² C³`。 -/
theorem exists_cube_decomposition (P : (ZMod 3)[X]) :
    ∃ A B K : (ZMod 3)[X], P = A ^ 3 + X * B ^ 3 + X ^ 2 * K ^ 3 := by
  induction P using Polynomial.induction_on with
  | C a =>
      refine ⟨Polynomial.C a, 0, 0, ?_⟩
      simp [← C_pow, zmod3_cube a]
  | add p q hp hq =>
      obtain ⟨A₁, B₁, K₁, h₁⟩ := hp
      obtain ⟨A₂, B₂, K₂, h₂⟩ := hq
      refine ⟨A₁ + A₂, B₁ + B₂, K₁ + K₂, ?_⟩
      rw [h₁, h₂, add_cube, add_cube, add_cube]
      ring
  | monomial n a hp =>
      obtain ⟨A, B, K, h⟩ := hp
      refine ⟨X * K, A, B, ?_⟩
      have hmul : Polynomial.C a * X ^ (n + 1) = (Polynomial.C a * X ^ n) * X := by
        rw [pow_succ]
        ring
      rw [hmul, h]
      ring

/-- 分解加导数：每个 `P` 都有同时给出导数公式的立方分解。 -/
theorem cube_decomposition_and_derivative (P : (ZMod 3)[X]) :
    ∃ A B C : (ZMod 3)[X], P = A ^ 3 + X * B ^ 3 + X ^ 2 * C ^ 3 ∧
      derivative P = B ^ 3 - X * C ^ 3 := by
  obtain ⟨A, B, C, h⟩ := exists_cube_decomposition P
  exact ⟨A, B, C, h, derivative_of_cube_decomposition h⟩

/-- 固定 `B, C` 时，`A ↦ A³ + X B³ + X² C³` 单射：固定导数类的自由度只有 `A`。 -/
theorem cube_fiber_injective (B C : (ZMod 3)[X]) :
    Function.Injective fun A : (ZMod 3)[X] => A ^ 3 + X * B ^ 3 + X ^ 2 * C ^ 3 := by
  intro A₁ A₂ h
  have hsum : A₁ ^ 3 = A₂ ^ 3 := by
    have hh : A₁ ^ 3 + (X * B ^ 3 + X ^ 2 * C ^ 3) =
        A₂ ^ 3 + (X * B ^ 3 + X ^ 2 * C ^ 3) := by
      rw [← add_assoc, ← add_assoc]
      exact h
    exact add_right_cancel hh
  have hzero : (A₁ - A₂) ^ 3 = 0 := by
    rw [sub_pow_char, hsum, sub_self]
  have h2 : (A₁ - A₂) * (A₁ - A₂) ^ 2 = 0 := by
    rw [← pow_succ']
    exact hzero
  rcases mul_eq_zero.mp h2 with h' | h'
  · exact sub_eq_zero.mp h'
  · have h3 : (A₁ - A₂) * (A₁ - A₂) = 0 := by
      simpa [pow_two] using h'
    rcases mul_eq_zero.mp h3 with h'' | h''
    · exact sub_eq_zero.mp h''
    · exact sub_eq_zero.mp h''

end CubeDecomposition

section DegreeBookkeeping

variable {R : Type*} [CommRing R] [CharP R 3] [Nontrivial R] [NoZeroDivisors R]

/-- `X * B³` 的次数是 `3 deg B + 1`。 -/
theorem natDegree_X_mul_cube (B : R[X]) (hB : B ≠ 0) :
    natDegree (X * B ^ 3) = 3 * natDegree B + 1 := by
  rw [natDegree_mul X_ne_zero (pow_ne_zero 3 hB), natDegree_X, natDegree_pow]
  omega

/-- `X² * K³` 的次数是 `3 deg K + 2`。 -/
theorem natDegree_X_sq_mul_cube (K : R[X]) (hK : K ≠ 0) :
    natDegree (X ^ 2 * K ^ 3) = 3 * natDegree K + 2 := by
  rw [natDegree_mul (pow_ne_zero 2 X_ne_zero) (pow_ne_zero 3 hK), natDegree_X_pow,
    natDegree_pow]
  omega

/-- `A` 支配另两项时，立方纤维的次数恰为 `3 deg A`：自由参数就是 `A`。 -/
theorem natDegree_cube_fiber {A B K : R[X]}
    (hAB : natDegree (X * B ^ 3) < natDegree (A ^ 3))
    (hAK : natDegree (X ^ 2 * K ^ 3) < natDegree (A ^ 3)) :
    natDegree (A ^ 3 + X * B ^ 3 + X ^ 2 * K ^ 3) = 3 * natDegree A := by
  have h1 : natDegree (A ^ 3 + X * B ^ 3) = natDegree (A ^ 3) :=
    natDegree_add_eq_left_of_natDegree_lt hAB
  rw [← h1] at hAK
  rw [natDegree_add_eq_left_of_natDegree_lt hAK, h1, natDegree_pow]

/-- 因此目标次数为 `m` 时，纤维上的 `A` 满足 `m = 3 deg A`。 -/
theorem natDegree_cube_fiber_eq {A B K : R[X]} {m : ℕ}
    (hAB : natDegree (X * B ^ 3) < natDegree (A ^ 3))
    (hAK : natDegree (X ^ 2 * K ^ 3) < natDegree (A ^ 3))
    (hm : natDegree (A ^ 3 + X * B ^ 3 + X ^ 2 * K ^ 3) = m) :
    m = 3 * natDegree A := by
  rw [← hm, natDegree_cube_fiber hAB hAK]

/-- `ZMod 3` 上模 `T` 的局部因子：`F(0) = 0` 时有两个允许类，否则一个。 -/
theorem zmod3_avoid_card (a : ZMod 3) :
    (Finset.univ.filter (fun c : ZMod 3 => c ≠ 0 ∧ c ≠ a)).card =
      if a = 0 then 2 else 1 := by
  revert a
  decide

end DegreeBookkeeping

-- 公理审计
#print axioms cube_decomposition_and_derivative
#print axioms cube_fiber_injective
#print axioms derivative_cube_target
#print axioms natDegree_cube_fiber_eq
#print axioms zmod3_avoid_card

end FormalDerivativeParity
