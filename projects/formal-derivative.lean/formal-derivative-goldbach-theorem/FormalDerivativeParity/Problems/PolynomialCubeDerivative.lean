import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Expand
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

section DominantSquare

/-- 特征三下 `ZMod 3` 上的立方就是 `expand 3`。 -/
theorem cube_eq_expand (A : (ZMod 3)[X]) : A ^ 3 = Polynomial.expand (ZMod 3) 3 A := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq => rw [add_cube, hp, hq, map_add]
  | monomial n a => rw [Polynomial.monomial_pow, zmod3_cube, Polynomial.expand_monomial]

/-- 指数不被 3 整除处，`A³` 的系数为零。 -/
theorem coeff_cube_eq_zero {A : (ZMod 3)[X]} {m : ℕ} (hm : ¬ 3 ∣ m) :
    (A ^ 3).coeff m = 0 := by
  rw [cube_eq_expand, Polynomial.coeff_expand (by norm_num), if_neg hm]

/-- 指数 `m ≢ 1 (mod 3)`（`m ≥ 1`）处，`T * B³` 的系数为零。 -/
theorem coeff_X_mul_cube_eq_zero {B : (ZMod 3)[X]} {m : ℕ} (hm : 1 ≤ m)
    (h : ¬ 3 ∣ m - 1) : (X * B ^ 3).coeff m = 0 := by
  rw [show X * B ^ 3 = X ^ 1 * B ^ 3 by ring, Polynomial.coeff_X_pow_mul', if_pos hm,
    coeff_cube_eq_zero h]

/-- 指数 `m ≢ 2 (mod 3)`（`m ≥ 2`）处，`T² * K³` 的系数为零。 -/
theorem coeff_X_sq_mul_cube_eq_zero {K : (ZMod 3)[X]} {m : ℕ} (hm : 2 ≤ m)
    (h : ¬ 3 ∣ m - 2) : (X ^ 2 * K ^ 3).coeff m = 0 := by
  rw [Polynomial.coeff_X_pow_mul', if_pos hm, coeff_cube_eq_zero h]

/-- 在 `3k+2` 处，三项之和的系数恰为 `K.coeff k`：另外两项在该指数处消失。 -/
theorem coeff_three_k_add_two {A B K : (ZMod 3)[X]} (k : ℕ) :
    (A ^ 3 + X * B ^ 3 + X ^ 2 * K ^ 3).coeff (3 * k + 2) = K.coeff k := by
  have h1 : (A ^ 3).coeff (3 * k + 2) = 0 := coeff_cube_eq_zero (by omega)
  have h2 : (X * B ^ 3).coeff (3 * k + 2) = 0 := by
    refine coeff_X_mul_cube_eq_zero (by omega) ?_
    have hsub : 3 * k + 2 - 1 = 3 * k + 1 := by omega
    rw [hsub]
    omega
  have h3 : (X ^ 2 * K ^ 3).coeff (3 * k + 2) = K.coeff k := by
    rw [Polynomial.coeff_X_pow_mul', if_pos (by omega)]
    have hsub : 3 * k + 2 - 2 = 3 * k := by omega
    rw [hsub, cube_eq_expand, Nat.mul_comm 3 k,
      Polynomial.coeff_expand_mul (by norm_num)]
  rw [coeff_add, coeff_add, h1, h2, h3, zero_add, zero_add]

/-- 目标次数 `≡ 2 (mod 3)` 时，三项之和必由 `T² * K³` 主导。 -/
theorem natDegree_dominant_sq {A B K : (ZMod 3)[X]} {k : ℕ}
    (hP : natDegree (A ^ 3 + X * B ^ 3 + X ^ 2 * K ^ 3) = 3 * k + 2) :
    K ≠ 0 ∧ natDegree K = k ∧ natDegree (X ^ 2 * K ^ 3) = 3 * k + 2 ∧
      natDegree (A ^ 3) < 3 * k + 2 ∧ natDegree (X * B ^ 3) < 3 * k + 2 := by
  classical
  have hPne : A ^ 3 + X * B ^ 3 + X ^ 2 * K ^ 3 ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hP
    omega
  have hlead : (A ^ 3 + X * B ^ 3 + X ^ 2 * K ^ 3).coeff (3 * k + 2) ≠ 0 := by
    rw [← hP, coeff_natDegree]
    exact fun h0 => hPne (Polynomial.leadingCoeff_eq_zero.mp h0)
  have hKcoeff : K.coeff k ≠ 0 := by
    intro h0
    exact hlead ((coeff_three_k_add_two (A := A) (B := B) (K := K) k).trans h0)
  have hKne : K ≠ 0 := by
    intro h0
    exact hKcoeff (by rw [h0]; simp)
  have hsq_le : natDegree (X ^ 2 * K ^ 3) ≤ 3 * k + 2 := by
    by_contra hle
    have hgt : 3 * k + 2 < natDegree (X ^ 2 * K ^ 3) := by omega
    have hne : X ^ 2 * K ^ 3 ≠ 0 := by
      intro h0
      rw [h0, natDegree_zero] at hgt
      omega
    have he : natDegree (X ^ 2 * K ^ 3) = 3 * natDegree K + 2 :=
      natDegree_X_sq_mul_cube K hKne
    have h1' : (A ^ 3).coeff (natDegree (X ^ 2 * K ^ 3)) = 0 := by
      refine coeff_cube_eq_zero ?_
      rw [he]
      omega
    have h2' : (X * B ^ 3).coeff (natDegree (X ^ 2 * K ^ 3)) = 0 := by
      refine coeff_X_mul_cube_eq_zero (by rw [he]; omega) ?_
      rw [he]
      have hsub : 3 * natDegree K + 2 - 1 = 3 * natDegree K + 1 := by omega
      rw [hsub]
      omega
    have h3' : (X ^ 2 * K ^ 3).coeff (natDegree (X ^ 2 * K ^ 3)) ≠ 0 := by
      rw [coeff_natDegree]
      exact fun h0 => hne (Polynomial.leadingCoeff_eq_zero.mp h0)
    have h0 : (A ^ 3 + X * B ^ 3 + X ^ 2 * K ^ 3).coeff
        (natDegree (X ^ 2 * K ^ 3)) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by omega)
    rw [coeff_add, coeff_add, h1', h2', zero_add, zero_add] at h0
    exact h3' h0
  have hKle : natDegree K ≤ k := by
    have he : natDegree (X ^ 2 * K ^ 3) = 3 * natDegree K + 2 :=
      natDegree_X_sq_mul_cube K hKne
    omega
  have hKge : k ≤ natDegree K := by
    by_contra hlt
    exact hKcoeff (coeff_eq_zero_of_natDegree_lt (by omega))
  have hKdeg : natDegree K = k := le_antisymm hKle hKge
  have hsqdeg : natDegree (X ^ 2 * K ^ 3) = 3 * k + 2 := by
    rw [natDegree_X_sq_mul_cube K hKne, hKdeg]
  have hA_le : natDegree (A ^ 3) ≤ 3 * k + 2 := by
    by_contra hle
    have hgt : 3 * k + 2 < natDegree (A ^ 3) := by omega
    have hne : A ^ 3 ≠ 0 := by
      intro h0
      rw [h0, natDegree_zero] at hgt
      omega
    have hAne : A ≠ 0 := by
      intro h0
      exact hne (by rw [h0]; simp)
    have he : natDegree (A ^ 3) = 3 * natDegree A :=
      natDegree_pow' (p := A) (n := 3) (pow_ne_zero 3 (fun h0 =>
        hAne (Polynomial.leadingCoeff_eq_zero.mp h0)))
    have h1' : (A ^ 3).coeff (natDegree (A ^ 3)) ≠ 0 := by
      rw [coeff_natDegree]
      exact fun h0 => hne (Polynomial.leadingCoeff_eq_zero.mp h0)
    have h2' : (X * B ^ 3).coeff (natDegree (A ^ 3)) = 0 := by
      refine coeff_X_mul_cube_eq_zero (by rw [he]; omega) ?_
      rw [he]
      have hsub : 3 * natDegree A - 1 = 3 * (natDegree A - 1) + 2 := by omega
      rw [hsub]
      omega
    have h3' : (X ^ 2 * K ^ 3).coeff (natDegree (A ^ 3)) = 0 := by
      refine coeff_X_sq_mul_cube_eq_zero (by rw [he]; omega) ?_
      rw [he]
      have hsub : 3 * natDegree A - 2 = 3 * (natDegree A - 1) + 1 := by omega
      rw [hsub]
      omega
    have h0 : (A ^ 3 + X * B ^ 3 + X ^ 2 * K ^ 3).coeff (natDegree (A ^ 3)) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by omega)
    rw [coeff_add, coeff_add, h2', h3', add_zero, add_zero] at h0
    exact h1' h0
  have hB_le : natDegree (X * B ^ 3) ≤ 3 * k + 2 := by
    by_contra hle
    have hgt : 3 * k + 2 < natDegree (X * B ^ 3) := by omega
    have hne : X * B ^ 3 ≠ 0 := by
      intro h0
      rw [h0, natDegree_zero] at hgt
      omega
    have hBne : B ≠ 0 := by
      intro h0
      exact hne (by rw [h0]; simp)
    have he : natDegree (X * B ^ 3) = 3 * natDegree B + 1 := natDegree_X_mul_cube B hBne
    have h1' : (A ^ 3).coeff (natDegree (X * B ^ 3)) = 0 := by
      refine coeff_cube_eq_zero ?_
      rw [he]
      omega
    have h2' : (X * B ^ 3).coeff (natDegree (X * B ^ 3)) ≠ 0 := by
      rw [coeff_natDegree]
      exact fun h0 => hne (Polynomial.leadingCoeff_eq_zero.mp h0)
    have h3' : (X ^ 2 * K ^ 3).coeff (natDegree (X * B ^ 3)) = 0 := by
      refine coeff_X_sq_mul_cube_eq_zero (by rw [he]; omega) ?_
      rw [he]
      have hsub : 3 * natDegree B + 1 - 2 = 3 * natDegree B - 1 := by omega
      rw [hsub]
      have hsub2 : 3 * natDegree B - 1 = 3 * (natDegree B - 1) + 2 := by omega
      rw [hsub2]
      omega
    have h0 : (A ^ 3 + X * B ^ 3 + X ^ 2 * K ^ 3).coeff (natDegree (X * B ^ 3)) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by omega)
    rw [coeff_add, coeff_add, h1', h3', zero_add, add_zero] at h0
    exact h2' h0
  have hA_lt : natDegree (A ^ 3) < 3 * k + 2 := by
    rcases lt_or_ge (natDegree (A ^ 3)) (3 * k + 2) with h | h
    · exact h
    · have heq : natDegree (A ^ 3) = 3 * k + 2 := le_antisymm hA_le h
      have hne : A ^ 3 ≠ 0 := by
        intro h0
        rw [h0, natDegree_zero] at heq
        omega
      have hlead' : (A ^ 3).coeff (3 * k + 2) ≠ 0 := by
        rw [← heq, coeff_natDegree]
        exact fun h0 => hne (Polynomial.leadingCoeff_eq_zero.mp h0)
      exact absurd (coeff_cube_eq_zero (A := A) (m := 3 * k + 2) (by omega)) hlead'
  have hB_lt : natDegree (X * B ^ 3) < 3 * k + 2 := by
    rcases lt_or_ge (natDegree (X * B ^ 3)) (3 * k + 2) with h | h
    · exact h
    · have heq : natDegree (X * B ^ 3) = 3 * k + 2 := le_antisymm hB_le h
      have hne : X * B ^ 3 ≠ 0 := by
        intro h0
        rw [h0, natDegree_zero] at heq
        omega
      have hlead' : (X * B ^ 3).coeff (3 * k + 2) ≠ 0 := by
        rw [← heq, coeff_natDegree]
        exact fun h0 => hne (Polynomial.leadingCoeff_eq_zero.mp h0)
      exact absurd (coeff_X_mul_cube_eq_zero (B := B) (by omega) (by
        have hsub : 3 * k + 2 - 1 = 3 * k + 1 := by omega
        rw [hsub]
        omega)) hlead'
  exact ⟨hKne, hKdeg, hsqdeg, hA_lt, hB_lt⟩

/-- 在 `3i` 处三项之和的系数就是 `A.coeff i`。 -/
theorem coeff_three_mul {A B C : (ZMod 3)[X]} (i : ℕ) :
    (A ^ 3 + X * B ^ 3 + X ^ 2 * C ^ 3).coeff (3 * i) = A.coeff i := by
  have h1 : (A ^ 3).coeff (3 * i) = A.coeff i := by
    rw [cube_eq_expand, Nat.mul_comm 3 i, Polynomial.coeff_expand_mul (by norm_num)]
  have h2 : (X * B ^ 3).coeff (3 * i) = 0 := by
    rcases i with _ | j
    · simpa using Polynomial.coeff_X_mul_zero (B ^ 3)
    · refine coeff_X_mul_cube_eq_zero (by omega) ?_
      have hsub : 3 * (j + 1) - 1 = 3 * j + 2 := by omega
      rw [hsub]
      omega
  have h3 : (X ^ 2 * C ^ 3).coeff (3 * i) = 0 := by
    rcases i with _ | j
    · rw [show 3 * 0 = 0 by norm_num, Polynomial.coeff_X_pow_mul', if_neg (by omega)]
    · refine coeff_X_sq_mul_cube_eq_zero (by omega) ?_
      have hsub : 3 * (j + 1) - 2 = 3 * j + 1 := by omega
      rw [hsub]
      omega
  rw [coeff_add, coeff_add, h1, h2, h3, add_zero, add_zero]

/-- 在 `3i+1` 处三项之和的系数就是 `B.coeff i`。 -/
theorem coeff_three_mul_add_one {A B C : (ZMod 3)[X]} (i : ℕ) :
    (A ^ 3 + X * B ^ 3 + X ^ 2 * C ^ 3).coeff (3 * i + 1) = B.coeff i := by
  have h1 : (A ^ 3).coeff (3 * i + 1) = 0 := coeff_cube_eq_zero (by omega)
  have h2 : (X * B ^ 3).coeff (3 * i + 1) = B.coeff i := by
    rw [show X * B ^ 3 = X ^ 1 * B ^ 3 by ring, Polynomial.coeff_X_pow_mul',
      if_pos (by omega)]
    have hsub : 3 * i + 1 - 1 = 3 * i := by omega
    rw [hsub, cube_eq_expand, Nat.mul_comm 3 i, Polynomial.coeff_expand_mul (by norm_num)]
  have h3 : (X ^ 2 * C ^ 3).coeff (3 * i + 1) = 0 := by
    rcases i with _ | j
    · rw [show 3 * 0 + 1 = 1 by norm_num, Polynomial.coeff_X_pow_mul', if_neg (by omega)]
    · refine coeff_X_sq_mul_cube_eq_zero (by omega) ?_
      have hsub : 3 * (j + 1) + 1 - 2 = 3 * j + 2 := by omega
      rw [hsub]
      omega
  rw [coeff_add, coeff_add, h1, h2, h3, zero_add, add_zero]

/-- 立方分解唯一：三个系数块由和唯一确定。 -/
theorem cube_decomposition_unique {A₁ B₁ C₁ A₂ B₂ C₂ : (ZMod 3)[X]}
    (h : A₁ ^ 3 + X * B₁ ^ 3 + X ^ 2 * C₁ ^ 3 =
      A₂ ^ 3 + X * B₂ ^ 3 + X ^ 2 * C₂ ^ 3) :
    A₁ = A₂ ∧ B₁ = B₂ ∧ C₁ = C₂ := by
  have hA : A₁ = A₂ := by
    ext i
    have hh := congrArg (fun p : (ZMod 3)[X] => p.coeff (3 * i)) h
    rw [coeff_three_mul, coeff_three_mul] at hh
    exact hh
  have hB : B₁ = B₂ := by
    ext i
    have hh := congrArg (fun p : (ZMod 3)[X] => p.coeff (3 * i + 1)) h
    rw [coeff_three_mul_add_one, coeff_three_mul_add_one] at hh
    exact hh
  have hC : C₁ = C₂ := by
    ext i
    have hh := congrArg (fun p : (ZMod 3)[X] => p.coeff (3 * i + 2)) h
    rw [coeff_three_k_add_two, coeff_three_k_add_two] at hh
    simpa using hh
  exact ⟨hA, hB, hC⟩

/-- 只有两个立方项时分解也唯一。 -/
theorem two_cube_decomposition_unique {A B A' B' : (ZMod 3)[X]}
    (h : A ^ 3 + X * B ^ 3 = A' ^ 3 + X * B' ^ 3) : A = A' ∧ B = B' := by
  have h' : A ^ 3 + X * B ^ 3 + X ^ 2 * (0 : (ZMod 3)[X]) ^ 3 =
      A' ^ 3 + X * B' ^ 3 + X ^ 2 * (0 : (ZMod 3)[X]) ^ 3 := by
    simpa using h
  have hh := cube_decomposition_unique h'
  exact ⟨hh.1, hh.2.1⟩

/-- 同型立方分解下，导数相同等价于两个立方项相同。 -/
theorem cube_terms_of_derivative {A B C A' B' C' : (ZMod 3)[X]}
    (h : derivative (A ^ 3 + X * B ^ 3 + X ^ 2 * C ^ 3) =
      derivative (A' ^ 3 + X * B' ^ 3 + X ^ 2 * C' ^ 3)) :
    B = B' ∧ C = C' := by
  rw [derivative_of_cube_decomposition rfl, derivative_of_cube_decomposition rfl] at h
  have h' : B ^ 3 + X * (-C) ^ 3 = B' ^ 3 + X * (-C') ^ 3 := by
    have h1 : B ^ 3 + X * (-C) ^ 3 = B ^ 3 - X * C ^ 3 := by ring
    have h2 : B' ^ 3 + X * (-C') ^ 3 = B' ^ 3 - X * C' ^ 3 := by ring
    rw [h1, h2, h]
  have hh := two_cube_decomposition_unique h'
  exact ⟨hh.1, neg_injective hh.2⟩

/-- 指数 `m < 2` 处，`T² * K³` 的系数为零。 -/
theorem coeff_X_sq_mul_cube_eq_zero_of_lt {K : (ZMod 3)[X]} {m : ℕ} (hm : m < 2) :
    (X ^ 2 * K ^ 3).coeff m = 0 := by
  rw [Polynomial.coeff_X_pow_mul', if_neg (by omega)]

/-- 目标次数 `≡ 0 (mod 3)`（至少 3 次）时 `A³` 主导。 -/
theorem natDegree_dominant_cube {A B K : (ZMod 3)[X]} {k : ℕ} (hk : 1 ≤ k)
    (hP : natDegree (A ^ 3 + X * B ^ 3 + X ^ 2 * K ^ 3) = 3 * k) :
    A ≠ 0 ∧ natDegree A = k ∧ natDegree (X * B ^ 3) < 3 * k ∧
      natDegree (X ^ 2 * K ^ 3) < 3 * k := by
  classical
  have hPne : A ^ 3 + X * B ^ 3 + X ^ 2 * K ^ 3 ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hP
    omega
  have hlead : (A ^ 3 + X * B ^ 3 + X ^ 2 * K ^ 3).coeff (3 * k) ≠ 0 := by
    rw [← hP, coeff_natDegree]
    exact fun h0 => hPne (Polynomial.leadingCoeff_eq_zero.mp h0)
  have hAcoeff : A.coeff k ≠ 0 := by
    intro h0
    exact hlead ((coeff_three_mul (A := A) (B := B) (C := K) k).trans h0)
  have hAne : A ≠ 0 := by
    intro h0
    exact hAcoeff (by rw [h0]; simp)
  have hAge : k ≤ natDegree A := by
    by_contra hlt
    exact hAcoeff (coeff_eq_zero_of_natDegree_lt (p := A) (n := k) (by omega))
  have hAdeg : natDegree (A ^ 3) = 3 * natDegree A :=
    natDegree_pow' (p := A) (n := 3) (pow_ne_zero 3 (fun h0 =>
      hAne (Polynomial.leadingCoeff_eq_zero.mp h0)))
  have hA_le : natDegree (A ^ 3) ≤ 3 * k := by
    by_contra hle
    have hgt : 3 * k < natDegree (A ^ 3) := by omega
    have hne : A ^ 3 ≠ 0 := by
      intro h0
      rw [h0, natDegree_zero] at hgt
      omega
    have h2' : (X * B ^ 3).coeff (natDegree (A ^ 3)) = 0 := by
      refine coeff_X_mul_cube_eq_zero (by rw [hAdeg]; omega) ?_
      rw [hAdeg]
      have hsub : 3 * natDegree A - 1 = 3 * (natDegree A - 1) + 2 := by omega
      rw [hsub]
      omega
    have h3' : (X ^ 2 * K ^ 3).coeff (natDegree (A ^ 3)) = 0 := by
      refine coeff_X_sq_mul_cube_eq_zero (by rw [hAdeg]; omega) ?_
      rw [hAdeg]
      have hsub : 3 * natDegree A - 2 = 3 * (natDegree A - 1) + 1 := by omega
      rw [hsub]
      omega
    have h1' : (A ^ 3).coeff (natDegree (A ^ 3)) ≠ 0 := by
      rw [coeff_natDegree]
      exact fun h0 => hne (Polynomial.leadingCoeff_eq_zero.mp h0)
    have h0 : (A ^ 3 + X * B ^ 3 + X ^ 2 * K ^ 3).coeff (natDegree (A ^ 3)) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by omega)
    rw [coeff_add, coeff_add, h2', h3', add_zero, add_zero] at h0
    exact h1' h0
  have hAdeg' : natDegree A = k := by omega
  have hB_le : natDegree (X * B ^ 3) ≤ 3 * k := by
    by_contra hle
    have hgt : 3 * k < natDegree (X * B ^ 3) := by omega
    have hne : X * B ^ 3 ≠ 0 := by
      intro h0
      rw [h0, natDegree_zero] at hgt
      omega
    have hBne : B ≠ 0 := by
      intro h0
      exact hne (by rw [h0]; simp)
    have he : natDegree (X * B ^ 3) = 3 * natDegree B + 1 := natDegree_X_mul_cube B hBne
    have h1' : (A ^ 3).coeff (natDegree (X * B ^ 3)) = 0 := by
      refine coeff_cube_eq_zero ?_
      rw [he]
      omega
    have h3' : (X ^ 2 * K ^ 3).coeff (natDegree (X * B ^ 3)) = 0 := by
      rcases Nat.eq_zero_or_pos (natDegree B) with hb | hb
      · refine coeff_X_sq_mul_cube_eq_zero_of_lt ?_
        rw [he, hb]
        omega
      · refine coeff_X_sq_mul_cube_eq_zero (by rw [he]; omega) ?_
        rw [he]
        have hsub : 3 * natDegree B + 1 - 2 = 3 * natDegree B - 1 := by omega
        rw [hsub]
        have hsub2 : 3 * natDegree B - 1 = 3 * (natDegree B - 1) + 2 := by omega
        rw [hsub2]
        omega
    have h2' : (X * B ^ 3).coeff (natDegree (X * B ^ 3)) ≠ 0 := by
      rw [coeff_natDegree]
      exact fun h0 => hne (Polynomial.leadingCoeff_eq_zero.mp h0)
    have h0 : (A ^ 3 + X * B ^ 3 + X ^ 2 * K ^ 3).coeff (natDegree (X * B ^ 3)) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by omega)
    rw [coeff_add, coeff_add, h1', h3', zero_add, add_zero] at h0
    exact h2' h0
  have hB_lt : natDegree (X * B ^ 3) < 3 * k := by
    rcases lt_or_ge (natDegree (X * B ^ 3)) (3 * k) with h | h
    · exact h
    · have heq : natDegree (X * B ^ 3) = 3 * k := le_antisymm hB_le h
      have hne : X * B ^ 3 ≠ 0 := by
        intro h0
        rw [h0, natDegree_zero] at heq
        omega
      have hlead' : (X * B ^ 3).coeff (3 * k) ≠ 0 := by
        rw [← heq, coeff_natDegree]
        exact fun h0 => hne (Polynomial.leadingCoeff_eq_zero.mp h0)
      refine absurd (coeff_X_mul_cube_eq_zero (B := B) (by omega) ?_) hlead'
      have hsub : 3 * k - 1 = 3 * (k - 1) + 2 := by omega
      rw [hsub]
      omega
  have hK_le : natDegree (X ^ 2 * K ^ 3) ≤ 3 * k := by
    by_contra hle
    have hgt : 3 * k < natDegree (X ^ 2 * K ^ 3) := by omega
    have hne : X ^ 2 * K ^ 3 ≠ 0 := by
      intro h0
      rw [h0, natDegree_zero] at hgt
      omega
    have hKne : K ≠ 0 := by
      intro h0
      exact hne (by rw [h0]; simp)
    have he : natDegree (X ^ 2 * K ^ 3) = 3 * natDegree K + 2 := natDegree_X_sq_mul_cube K hKne
    have h1' : (A ^ 3).coeff (natDegree (X ^ 2 * K ^ 3)) = 0 := by
      refine coeff_cube_eq_zero ?_
      rw [he]
      omega
    have h2' : (X * B ^ 3).coeff (natDegree (X ^ 2 * K ^ 3)) = 0 := by
      refine coeff_X_mul_cube_eq_zero (by rw [he]; omega) ?_
      rw [he]
      have hsub : 3 * natDegree K + 2 - 1 = 3 * natDegree K + 1 := by omega
      rw [hsub]
      omega
    have h3' : (X ^ 2 * K ^ 3).coeff (natDegree (X ^ 2 * K ^ 3)) ≠ 0 := by
      rw [coeff_natDegree]
      exact fun h0 => hne (Polynomial.leadingCoeff_eq_zero.mp h0)
    have h0 : (A ^ 3 + X * B ^ 3 + X ^ 2 * K ^ 3).coeff (natDegree (X ^ 2 * K ^ 3)) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by omega)
    rw [coeff_add, coeff_add, h1', h2', zero_add, zero_add] at h0
    exact h3' h0
  have hK_lt : natDegree (X ^ 2 * K ^ 3) < 3 * k := by
    rcases lt_or_ge (natDegree (X ^ 2 * K ^ 3)) (3 * k) with h | h
    · exact h
    · have heq : natDegree (X ^ 2 * K ^ 3) = 3 * k := le_antisymm hK_le h
      have hne : X ^ 2 * K ^ 3 ≠ 0 := by
        intro h0
        rw [h0, natDegree_zero] at heq
        omega
      have hlead' : (X ^ 2 * K ^ 3).coeff (3 * k) ≠ 0 := by
        rw [← heq, coeff_natDegree]
        exact fun h0 => hne (Polynomial.leadingCoeff_eq_zero.mp h0)
      refine absurd (coeff_X_sq_mul_cube_eq_zero (by omega) ?_) hlead'
      have hsub : 3 * k - 2 = 3 * (k - 1) + 1 := by omega
      rw [hsub]
      omega
  exact ⟨hAne, hAdeg', hB_lt, hK_lt⟩

/-- 目标次数 `≡ 1 (mod 3)` 时 `T * B³` 主导。 -/
theorem natDegree_dominant_X_mul {A B K : (ZMod 3)[X]} {k : ℕ}
    (hP : natDegree (A ^ 3 + X * B ^ 3 + X ^ 2 * K ^ 3) = 3 * k + 1) :
    B ≠ 0 ∧ natDegree B = k ∧ natDegree (X ^ 2 * K ^ 3) < 3 * k + 1 ∧
      natDegree (A ^ 3) < 3 * k + 1 := by
  classical
  have hPne : A ^ 3 + X * B ^ 3 + X ^ 2 * K ^ 3 ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hP
    omega
  have hlead : (A ^ 3 + X * B ^ 3 + X ^ 2 * K ^ 3).coeff (3 * k + 1) ≠ 0 := by
    rw [← hP, coeff_natDegree]
    exact fun h0 => hPne (Polynomial.leadingCoeff_eq_zero.mp h0)
  have hBcoeff : B.coeff k ≠ 0 := by
    intro h0
    exact hlead ((coeff_three_mul_add_one (A := A) (B := B) (C := K) k).trans h0)
  have hBne : B ≠ 0 := by
    intro h0
    exact hBcoeff (by rw [h0]; simp)
  have hBge : k ≤ natDegree B := by
    by_contra hlt
    exact hBcoeff (coeff_eq_zero_of_natDegree_lt (p := B) (n := k) (by omega))
  have hBdeg : natDegree (X * B ^ 3) = 3 * natDegree B + 1 := natDegree_X_mul_cube B hBne
  have hB_le : natDegree (X * B ^ 3) ≤ 3 * k + 1 := by
    by_contra hle
    have hgt : 3 * k + 1 < natDegree (X * B ^ 3) := by omega
    have hne : X * B ^ 3 ≠ 0 := by
      intro h0
      rw [h0, natDegree_zero] at hgt
      omega
    have h2' : (A ^ 3).coeff (natDegree (X * B ^ 3)) = 0 := by
      refine coeff_cube_eq_zero ?_
      rw [hBdeg]
      omega
    have h3' : (X ^ 2 * K ^ 3).coeff (natDegree (X * B ^ 3)) = 0 := by
      refine coeff_X_sq_mul_cube_eq_zero (by rw [hBdeg]; omega) ?_
      rw [hBdeg]
      have hsub : 3 * natDegree B + 1 - 2 = 3 * natDegree B - 1 := by omega
      rw [hsub]
      have hsub2 : 3 * natDegree B - 1 = 3 * (natDegree B - 1) + 2 := by omega
      rw [hsub2]
      omega
    have h1' : (X * B ^ 3).coeff (natDegree (X * B ^ 3)) ≠ 0 := by
      rw [coeff_natDegree]
      exact fun h0 => hne (Polynomial.leadingCoeff_eq_zero.mp h0)
    have h0 : (A ^ 3 + X * B ^ 3 + X ^ 2 * K ^ 3).coeff (natDegree (X * B ^ 3)) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by omega)
    rw [coeff_add, coeff_add, h2', h3', zero_add, add_zero] at h0
    exact h1' h0
  have hBdeg' : natDegree B = k := by omega
  have hA_le : natDegree (A ^ 3) ≤ 3 * k + 1 := by
    by_contra hle
    have hgt : 3 * k + 1 < natDegree (A ^ 3) := by omega
    have hne : A ^ 3 ≠ 0 := by
      intro h0
      rw [h0, natDegree_zero] at hgt
      omega
    have hAne : A ≠ 0 := by
      intro h0
      exact hne (by rw [h0]; simp)
    have he : natDegree (A ^ 3) = 3 * natDegree A :=
      natDegree_pow' (p := A) (n := 3) (pow_ne_zero 3 (fun h0 =>
        hAne (Polynomial.leadingCoeff_eq_zero.mp h0)))
    have h2' : (X * B ^ 3).coeff (natDegree (A ^ 3)) = 0 := by
      refine coeff_X_mul_cube_eq_zero (by rw [he]; omega) ?_
      rw [he]
      have hsub : 3 * natDegree A - 1 = 3 * (natDegree A - 1) + 2 := by omega
      rw [hsub]
      omega
    have h3' : (X ^ 2 * K ^ 3).coeff (natDegree (A ^ 3)) = 0 := by
      refine coeff_X_sq_mul_cube_eq_zero (by rw [he]; omega) ?_
      rw [he]
      have hsub : 3 * natDegree A - 2 = 3 * (natDegree A - 1) + 1 := by omega
      rw [hsub]
      omega
    have h1' : (A ^ 3).coeff (natDegree (A ^ 3)) ≠ 0 := by
      rw [coeff_natDegree]
      exact fun h0 => hne (Polynomial.leadingCoeff_eq_zero.mp h0)
    have h0 : (A ^ 3 + X * B ^ 3 + X ^ 2 * K ^ 3).coeff (natDegree (A ^ 3)) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by omega)
    rw [coeff_add, coeff_add, h2', h3', add_zero, add_zero] at h0
    exact h1' h0
  have hA_lt : natDegree (A ^ 3) < 3 * k + 1 := by
    rcases lt_or_ge (natDegree (A ^ 3)) (3 * k + 1) with h | h
    · exact h
    · have heq : natDegree (A ^ 3) = 3 * k + 1 := le_antisymm hA_le h
      have hne : A ^ 3 ≠ 0 := by
        intro h0
        rw [h0, natDegree_zero] at heq
        omega
      have hlead' : (A ^ 3).coeff (3 * k + 1) ≠ 0 := by
        rw [← heq, coeff_natDegree]
        exact fun h0 => hne (Polynomial.leadingCoeff_eq_zero.mp h0)
      exact absurd (coeff_cube_eq_zero (A := A) (m := 3 * k + 1) (by omega)) hlead'
  have hK_le : natDegree (X ^ 2 * K ^ 3) ≤ 3 * k + 1 := by
    by_contra hle
    have hgt : 3 * k + 1 < natDegree (X ^ 2 * K ^ 3) := by omega
    have hne : X ^ 2 * K ^ 3 ≠ 0 := by
      intro h0
      rw [h0, natDegree_zero] at hgt
      omega
    have hKne : K ≠ 0 := by
      intro h0
      exact hne (by rw [h0]; simp)
    have he : natDegree (X ^ 2 * K ^ 3) = 3 * natDegree K + 2 :=
      natDegree_X_sq_mul_cube K hKne
    have h1' : (A ^ 3).coeff (natDegree (X ^ 2 * K ^ 3)) = 0 := by
      refine coeff_cube_eq_zero ?_
      rw [he]
      omega
    have h2' : (X * B ^ 3).coeff (natDegree (X ^ 2 * K ^ 3)) = 0 := by
      refine coeff_X_mul_cube_eq_zero (by rw [he]; omega) ?_
      rw [he]
      have hsub : 3 * natDegree K + 2 - 1 = 3 * natDegree K + 1 := by omega
      rw [hsub]
      omega
    have h3' : (X ^ 2 * K ^ 3).coeff (natDegree (X ^ 2 * K ^ 3)) ≠ 0 := by
      rw [coeff_natDegree]
      exact fun h0 => hne (Polynomial.leadingCoeff_eq_zero.mp h0)
    have h0 : (A ^ 3 + X * B ^ 3 + X ^ 2 * K ^ 3).coeff
        (natDegree (X ^ 2 * K ^ 3)) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by omega)
    rw [coeff_add, coeff_add, h1', h2', zero_add, zero_add] at h0
    exact h3' h0
  have hK_lt : natDegree (X ^ 2 * K ^ 3) < 3 * k + 1 := by
    rcases lt_or_ge (natDegree (X ^ 2 * K ^ 3)) (3 * k + 1) with h | h
    · exact h
    · have heq : natDegree (X ^ 2 * K ^ 3) = 3 * k + 1 := le_antisymm hK_le h
      have hne : X ^ 2 * K ^ 3 ≠ 0 := by
        intro h0
        rw [h0, natDegree_zero] at heq
        omega
      have hlead' : (X ^ 2 * K ^ 3).coeff (3 * k + 1) ≠ 0 := by
        rw [← heq, coeff_natDegree]
        exact fun h0 => hne (Polynomial.leadingCoeff_eq_zero.mp h0)
      rcases Nat.eq_zero_or_pos k with hk | hk
      · rw [hk, show 3 * 0 + 1 = 1 by norm_num] at hlead'
        exact absurd (coeff_X_sq_mul_cube_eq_zero_of_lt (by norm_num)) hlead'
      · refine absurd (coeff_X_sq_mul_cube_eq_zero (by omega) ?_) hlead'
        have hsub : 3 * k + 1 - 2 = 3 * k - 1 := by omega
        rw [hsub]
        have hsub2 : 3 * k - 1 = 3 * (k - 1) + 2 := by omega
        rw [hsub2]
        omega
  exact ⟨hBne, hBdeg', hK_lt, hA_lt⟩

/-- `F = H³` 时互补端的块分解：`H³ − (A³ + T B³ + T² C³) = (H−A)³ + T(−B)³ + T²(−C)³`。 -/
theorem cube_target_decomposition (H A B C : (ZMod 3)[X]) :
    H ^ 3 - (A ^ 3 + X * B ^ 3 + X ^ 2 * C ^ 3) =
      (H - A) ^ 3 + X * (-B) ^ 3 + X ^ 2 * (-C) ^ 3 := by
  have h1 : (H - A) ^ 3 = H ^ 3 - A ^ 3 := by
    rw [sub_eq_add_neg, add_cube, show (-A) ^ 3 = -(A ^ 3) by ring]
    ring
  rw [h1]
  ring

/-- `F = H³` 且加数次数为 `3h−1` 时，互补端的 `A` 槽是 `H − A` 且次数恰为 `h`。 -/
theorem cube_target_dominant {H A B C : (ZMod 3)[X]} {h : ℕ} (hh : 1 ≤ h)
    (hH : natDegree H = h)
    (hP : natDegree (A ^ 3 + X * B ^ 3 + X ^ 2 * C ^ 3) = 3 * h - 1) :
    natDegree (H - A) = h ∧ natDegree (X * (-B) ^ 3) < 3 * h ∧
      natDegree (X ^ 2 * (-C) ^ 3) < 3 * h := by
  classical
  have hP' : natDegree (A ^ 3 + X * B ^ 3 + X ^ 2 * C ^ 3) = 3 * (h - 1) + 2 := by
    rw [hP]
    omega
  have hHne : H ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hH
    omega
  have hH3 : natDegree (H ^ 3) = 3 * h := by
    rw [natDegree_pow' (p := H) (n := 3) (pow_ne_zero 3 (fun h0 =>
      hHne (Polynomial.leadingCoeff_eq_zero.mp h0))), hH]
  have hQdeg : natDegree (H ^ 3 - (A ^ 3 + X * B ^ 3 + X ^ 2 * C ^ 3)) = 3 * h := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [hH3]; omega), hH3]
  have hQ : natDegree ((H - A) ^ 3 + X * (-B) ^ 3 + X ^ 2 * (-C) ^ 3) = 3 * h := by
    rw [← cube_target_decomposition]
    exact hQdeg
  obtain ⟨-, hHA, hXB, hXC⟩ :=
    natDegree_dominant_cube (A := H - A) (B := -B) (K := -C) hh hQ
  exact ⟨hHA, hXB, hXC⟩

end DominantSquare

-- 公理审计
#print axioms cube_decomposition_and_derivative
#print axioms cube_fiber_injective
#print axioms derivative_cube_target
#print axioms natDegree_cube_fiber_eq
#print axioms zmod3_avoid_card
#print axioms cube_eq_expand
#print axioms coeff_cube_eq_zero
#print axioms coeff_three_k_add_two
#print axioms natDegree_dominant_sq
#print axioms coeff_three_mul
#print axioms coeff_three_mul_add_one
#print axioms cube_decomposition_unique
#print axioms two_cube_decomposition_unique
#print axioms cube_terms_of_derivative
#print axioms natDegree_dominant_cube
#print axioms natDegree_dominant_X_mul
#print axioms cube_target_decomposition
#print axioms cube_target_dominant

end FormalDerivativeParity
