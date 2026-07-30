import FormalDerivativeSzpiro.MordellSixFold
import FormalDerivative.Algebra.FunctionField

/-!
# 导数约束高重数（函数域对照，蓝图第 3 条）

记录 Wronskian 如何约束 `D = A³ − B²` 的高重数部分：

* `mordell_divRadical_dvd_wronskian`：`D` 的平方-full 部分
  `divRadical D = D / rad D` 整除两项幂的 Wronskian `W(A³, −B²)`；
* `mordell_multiplicity_degree`：`deg D = deg rad D + deg divRad D`；
* `mordell_multiplicity_bound`：`deg D ≤ deg rad D + 3 deg A + 2 deg B`。

这是从仿射六倍界到导体口径的中间记录：`D` 的重数 ≥ 2 的位
只能由导数（Wronskian）看见，不在 `rad D` 的支撑里；
一般函数域的对应物在 `GeneralField.lean` 的骨干不等式。
-/

namespace FormalDerivative.Szpiro

open Polynomial EuclideanDomain UniqueFactorizationMonoid

noncomputable section

set_option maxHeartbeats 10000000

variable {F : Type*} [Field F] [DecidableEq F] [CharZero F]

/-- **平方-full 部分整除 Wronskian**。 -/
theorem mordell_divRadical_dvd_wronskian {A B : Polynomial F} (hA : A ≠ 0) (hB : B ≠ 0)
    (hAB : IsCoprime A B) (hD : A ^ 3 - B ^ 2 ≠ 0) :
    divRadical (A ^ 3 - B ^ 2) ∣ Polynomial.wronskian (A ^ 3) (-B ^ 2) := by
  set D := A ^ 3 - B ^ 2 with hDdef
  have hX : A ^ 3 ≠ 0 := pow_ne_zero 3 hA
  have hY : -B ^ 2 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hB)
  have hXY : IsCoprime (A ^ 3) (-B ^ 2) :=
    ((hAB.pow_left (m := 3)).pow_right (n := 2)).neg_right
  have hXD : IsCoprime (A ^ 3) D := by
    rw [hDdef]
    exact isCoprime_mordell_left hA hAB
  have hYD : IsCoprime (-B ^ 2) D := by
    rw [hDdef]
    exact isCoprime_mordell_right hB hAB
  have hsum : A ^ 3 + (-B ^ 2) + (-D) = 0 := by
    rw [hDdef]
    abel
  have hcore := polynomial_divRadical_dvd_wronskian hY (neg_ne_zero.mpr hD) hXY hsum
  have hcop2 : IsCoprime (A ^ 3 * -B ^ 2) (-D) :=
    IsCoprime.mul_left hXD.neg_right hYD.neg_right
  have hsplit : divRadical (A ^ 3 * -B ^ 2 * -D) =
      divRadical (A ^ 3) * divRadical (-B ^ 2) * divRadical (-D) := by
    rw [divRadical_mul hcop2, divRadical_mul hXY]
  have hr : radical (-D) = radical D := by
    rw [show (-D) = (-1 : Polynomial F) * D from by ring,
      radical_mul_of_isUnit_left (isUnit_one.neg : IsUnit (-1 : Polynomial F))]
  have hnegD : divRadical (-D) = -divRadical D := by
    refine ((eq_divRadical (a := -D) (x := -divRadical D) ?_)).symm
    rw [hr, mul_neg, radical_mul_divRadical (a := D)]
  refine dvd_trans ?_ hcore
  rw [hsplit, hnegD]
  exact ⟨-(divRadical (A ^ 3) * divRadical (-B ^ 2)), by ring⟩

/-- 平方-free 与平方-full 部分的次数分解。 -/
theorem mordell_multiplicity_degree {A B : Polynomial F} (hD : A ^ 3 - B ^ 2 ≠ 0) :
    (A ^ 3 - B ^ 2).natDegree =
      (radical (A ^ 3 - B ^ 2)).natDegree +
        (divRadical (A ^ 3 - B ^ 2)).natDegree := by
  have h : (radical (A ^ 3 - B ^ 2) * divRadical (A ^ 3 - B ^ 2)).natDegree =
      (radical (A ^ 3 - B ^ 2)).natDegree + (divRadical (A ^ 3 - B ^ 2)).natDegree :=
    natDegree_mul radical_ne_zero (divRadical_ne_zero hD)
  rw [radical_mul_divRadical (a := A ^ 3 - B ^ 2)] at h
  exact h

/-- **导数约束高重数**：`deg D ≤ deg rad D + 3 deg A + 2 deg B`。

高重数部分 `divRadical D` 的次数不超过 Wronskian 次数，
而 Wronskian 次数严格小于两项幂的次数之和。 -/
theorem mordell_multiplicity_bound {A B : Polynomial F} (hA : A ≠ 0) (hB : B ≠ 0)
    (hAB : IsCoprime A B) (hD : A ^ 3 - B ^ 2 ≠ 0)
    (hne : A.natDegree ≠ 0 ∨ B.natDegree ≠ 0) :
    (A ^ 3 - B ^ 2).natDegree ≤
      (radical (A ^ 3 - B ^ 2)).natDegree + 3 * A.natDegree + 2 * B.natDegree := by
  have hW0 : Polynomial.wronskian (A ^ 3) (-B ^ 2) ≠ 0 := by
    intro hW
    rw [Polynomial.wronskian] at hW
    obtain ⟨h1, h2⟩ := isConstant_of_wronskian_eq_zero (pow_ne_zero 3 hA)
      (neg_ne_zero.mpr (pow_ne_zero 2 hB))
      ((hAB.pow_left (m := 3)).pow_right (n := 2)).neg_right
      (show Polynomial.derivative (A ^ 3) * (-B ^ 2) -
          A ^ 3 * Polynomial.derivative (-B ^ 2) = 0
        from by rw [← neg_eq_zero, neg_sub]; exact hW)
    rcases hne with h | h
    · rw [natDegree_pow A 3] at h1
      omega
    · rw [show ((-B ^ 2)).natDegree = (B ^ 2).natDegree from natDegree_neg (B ^ 2),
        natDegree_pow B 2] at h2
      omega
  have hdeg := mordell_multiplicity_degree hD
  have hle : (divRadical (A ^ 3 - B ^ 2)).natDegree ≤
      (Polynomial.wronskian (A ^ 3) (-B ^ 2)).natDegree := by
    obtain ⟨q, hq⟩ := mordell_divRadical_dvd_wronskian hA hB hAB hD
    have hq0 : q ≠ 0 := by
      intro h
      rw [h, mul_zero] at hq
      exact hW0 hq
    rw [hq, natDegree_mul (divRadical_ne_zero hD) hq0]
    omega
  have hw := polynomial_natDegree_wronskian_lt_add hW0
  have hX : (A ^ 3).natDegree = 3 * A.natDegree := natDegree_pow A 3
  have hY : ((-B ^ 2)).natDegree = 2 * B.natDegree := by
    rw [show ((-B ^ 2)).natDegree = (B ^ 2).natDegree from natDegree_neg (B ^ 2),
      natDegree_pow B 2]
  omega

end

end FormalDerivative.Szpiro
