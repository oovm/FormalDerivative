import FormalDerivativeSylvester.TwoPrimeEquations
import Mathlib.FieldTheory.Perfect

set_option maxHeartbeats 800000

/-!
# 两因子情形的导数矛盾

奇完全性给出 `a,b` 均为偶数，以及 `S(P,a)=Q^b`。
写 `a=2c`，则 `S(P,2c)` 的普通导数为 `P' * ∑_{j<c}P^{2j}`，非零；
但 `Q^b` 在 `b` 为偶数时导数为零。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

variable {P Q : F2Poly}

/-- 偶数项子和 `1 + P² + … + P^{2(c-1)}`。 -/
def evenGeomSum (P : F2Poly) (c : ℕ) : F2Poly :=
  ∑ j ∈ Finset.range c, (P ^ 2) ^ j

@[simp] theorem evenGeomSum_zero (P : F2Poly) : evenGeomSum P 0 = 0 := by
  simp [evenGeomSum]

theorem evenGeomSum_succ (P : F2Poly) (c : ℕ) :
    evenGeomSum P (c + 1) = evenGeomSum P c + (P ^ 2) ^ c := by
  rw [evenGeomSum, Finset.sum_range_succ]
  rfl

/-- 偶数次幂的普通导数为零。 -/
theorem derivative_pow_of_even (P : F2Poly) {n : ℕ} (hn : Even n) :
    derivative (P ^ n) = 0 := by
  rw [derivative_pow]
  have hzero : ((n : ZMod 2)) = 0 := Even.natCast_zmod_two hn
  rw [hzero]
  simp only [C_0, zero_mul]

/-- 奇数次幂的普通导数为 `P^(n-1) P'`。 -/
theorem derivative_pow_of_odd (P : F2Poly) {n : ℕ} (hn : Odd n) :
    derivative (P ^ n) = P ^ (n - 1) * derivative P := by
  rw [derivative_pow]
  have hone : ((n : ZMod 2)) = 1 := Odd.natCast_zmod_two hn
  rw [hone]
  simp only [C_1, one_mul]

/-- 偶数项子和的导数为零。 -/
theorem derivative_evenGeomSum (P : F2Poly) (c : ℕ) :
    derivative (evenGeomSum P c) = 0 := by
  rw [evenGeomSum, derivative_sum]
  apply Finset.sum_eq_zero
  intro j _
  have hpow : (P ^ 2) ^ j = P ^ (2 * j) := by
    rw [← pow_mul]
  rw [hpow]
  exact derivative_pow_of_even P ⟨j, by omega⟩

/-- 偶数项子和首一：最高项 `(P²)^{c-1}` 不被低次项抵消。 -/
theorem evenGeomSum_monic (hP : Irreducible P) (hPM : P.Monic)
    (c : ℕ) (hc : 0 < c) : (evenGeomSum P c).Monic := by
  induction c with
  | zero => exact (Nat.lt_irrefl 0 hc).elim
  | succ c ih =>
      cases c with
      | zero => simp [evenGeomSum]
      | succ d =>
          rw [evenGeomSum_succ]
          have hPdeg : 0 < P.natDegree := by
            by_contra hdeg
            have h0 : P.natDegree = 0 := by omega
            exact hP.not_isUnit ((hPM.natDegree_eq_zero).mp h0 ▸ isUnit_one)
          have hlast : ((P ^ 2) ^ (d + 1)).Monic :=
            Polynomial.Monic.pow (Polynomial.Monic.pow hPM 2) (d + 1)
          have hlt : (evenGeomSum P (d + 1)).natDegree <
              ((P ^ 2) ^ (d + 1)).natDegree := by
            have hsumdeg : (evenGeomSum P (d + 1)).natDegree ≤ d * (2 * P.natDegree) := by
              calc
                (evenGeomSum P (d + 1)).natDegree ≤
                    Finset.sup (Finset.range (d + 1))
                      (fun j => ((P ^ 2) ^ j).natDegree) := natDegree_sum_le _ _
                _ ≤ d * (2 * P.natDegree) := by
                  rw [Finset.sup_le_iff]
                  intro j hj
                  have hj' : j ≤ d := by simpa using Finset.mem_range.mp hj
                  rw [natDegree_pow, natDegree_pow]
                  nlinarith
            rw [natDegree_pow, natDegree_pow]
            nlinarith
          exact hlast.add_of_right (degree_lt_degree hlt)

/-- 偶数项子和非零。 -/
theorem evenGeomSum_ne_zero (hP : Irreducible P) (hPM : P.Monic)
    (c : ℕ) (hc : 0 < c) : evenGeomSum P c ≠ 0 :=
  (evenGeomSum_monic hP hPM c hc).ne_zero

/-- `S(P,2c)` 的普通导数等于 `P' * evenGeomSum P c`。 -/
theorem derivative_geomSum_two_mul (P : F2Poly) (c : ℕ) :
    derivative (geomSum P (2 * c)) = derivative P * evenGeomSum P c := by
  induction c with
  | zero => simp [geomSum]
  | succ c ih =>
      have hodd : Odd (2 * c + 1) := ⟨c, by omega⟩
      have heven : Even (2 * c + 2) := ⟨c + 1, by omega⟩
      have hrec : geomSum P (2 * (c + 1)) =
          geomSum P (2 * c) + P ^ (2 * c + 1) + P ^ (2 * c + 2) := by
        rw [show 2 * (c + 1) = 2 * c + 2 by omega,
          show 2 * c + 2 = (2 * c + 1) + 1 by omega, geomSum_succ,
          show 2 * c + 1 = (2 * c) + 1 by omega, geomSum_succ]
      rw [hrec, derivative_add, derivative_add, ih,
        derivative_pow_of_odd P hodd, derivative_pow_of_even P heven]
      rw [show 2 * c + 1 - 1 = 2 * c by omega, evenGeomSum_succ]
      rw [show (P ^ 2) ^ c = P ^ (2 * c) by rw [pow_mul]]
      ring

/-- 有限域上的不可约多项式可分，故普通导数非零。 -/
theorem derivative_ne_zero_of_irreducible (hP : Irreducible P) :
    derivative P ≠ 0 := by
  have hsep : P.Separable := PerfectField.separable_of_irreducible hP
  exact (Polynomial.separable_iff_derivative_ne_zero hP).mp hsep

/-- **两素因子情形排除。** 两个指数均为正偶数时，局部幂等式不可能成立。 -/
theorem no_oddPerfect_two_pow {a b : ℕ} {hF : P ^ a * Q ^ b ≠ 0}
    (hPerfect : OddPerfectPolynomial (P ^ a * Q ^ b) hF)
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic) (hPQ : P ≠ Q)
    (ha : 0 < a) (hb : 0 < b) : False := by
  have hevenA : Even a := by
    have hE := oddPerfect_multiplicity_even hPerfect hP
    rwa [multiplicity_P_two_pow hP hPM hQ hQM hPQ a b] at hE
  have hevenB : Even b := by
    have hE := oddPerfect_multiplicity_even hPerfect hQ
    rwa [multiplicity_Q_two_pow hP hPM hQ hQM hPQ a b] at hE
  obtain ⟨c, hcA⟩ := hevenA
  have haEq : a = 2 * c := by omega
  have hc : 0 < c := by omega
  have hEq := geomSum_P_eq_Q_pow hPerfect hP hPM hQ hQM hPQ
  rw [haEq] at hEq
  have hder := congrArg derivative hEq
  rw [derivative_geomSum_two_mul, derivative_pow_of_even Q hevenB] at hder
  have hP' : derivative P ≠ 0 := derivative_ne_zero_of_irreducible hP
  have hE : evenGeomSum P c ≠ 0 := evenGeomSum_ne_zero hP hPM c hc
  have hne : derivative P * evenGeomSum P c ≠ 0 := mul_ne_zero hP' hE
  exact hne hder

end

end FormalDerivativeSylvester
