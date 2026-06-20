import FormalDerivativeSylvester.DegreeEquations
import Mathlib.Algebra.CharP.Two

/-!
# 同次数互异素多项式的局部几何和互斥

这是 Gallardo–Rahavandrainy (2007), Lemma 4.1 的多项式形式。若 `deg P = deg Q`、
`Q ∣ σ(P²)` 且 `P ∣ σ(Q²)`，写 `σ(Q²) = P * B`。在 `𝔽₂[T]` 中，由
`P³ + 1 = (P + 1) * σ(P²)` 与 `P * B + 1 = Q * (Q + 1)` 可得
`Q ∣ B + P²`，继而 `Q ∣ B² + B + 1`。于是
`Q ∣ (P + B) * (P + B + 1)`。两个因子若为非零多项式，其次数都严格小于
`deg Q`，故只能为零；两个零因子情形分别由整除关系和在 `0` 处的取值排除。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

private theorem f2_two_eq_zero : (2 : F2Poly) = 0 := CharTwo.two_eq_zero

/-- 三项几何和的显式形式。 -/
theorem geomSum_two_eq (P : F2Poly) : geomSum P 2 = P ^ 2 + P + 1 := by
  rw [geomSum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, pow_one]
  ring

/-- 在特征二中，`(P + 1) * σ(P²) = P³ + 1`。 -/
theorem add_one_mul_geomSum_two (P : F2Poly) :
    (P + 1) * geomSum P 2 = P ^ 3 + 1 := by
  rw [geomSum_two_eq]
  calc
    (P + 1) * (P ^ 2 + P + 1) = P ^ 3 + 1 + 2 * (P ^ 2 + P) := by ring
    _ = P ^ 3 + 1 := by rw [f2_two_eq_zero]; ring

/-- 由 `Q ∣ σ(P²)` 得 `Q ∣ P³ + 1`。 -/
theorem dvd_pow_three_add_one_of_dvd_geomSum_two {P Q : F2Poly}
    (hQdiv : Q ∣ geomSum P 2) : Q ∣ P ^ 3 + 1 := by
  have hmul : Q ∣ (P + 1) * geomSum P 2 := hQdiv.mul_left (P + 1)
  rwa [add_one_mul_geomSum_two] at hmul

/-- 两个同次数的首一多项式之和，次数严格下降；包括和为零的情形。 -/
theorem natDegree_add_lt_of_monic_sameDegree {P B : F2Poly}
    (hP : P.Monic) (hB : B.Monic) (hdeg : P.natDegree = B.natDegree)
    (hPpos : 0 < P.natDegree) : (P + B).natDegree < P.natDegree := by
  have hle : (P + B).natDegree ≤ P.natDegree := by
    calc
      (P + B).natDegree ≤ max P.natDegree B.natDegree := natDegree_add_le P B
      _ = P.natDegree := by rw [hdeg, max_self]
  by_contra hnot
  have heq : (P + B).natDegree = P.natDegree := by omega
  have hne : P + B ≠ 0 := by
    intro hzero
    rw [hzero, natDegree_zero] at heq
    omega
  have hlc : leadingCoeff (P + B) ≠ 0 := leadingCoeff_ne_zero.mpr hne
  have hcoeffne : (P + B).coeff P.natDegree ≠ 0 := by
    rw [← heq, coeff_natDegree]
    exact hlc
  have hcoeffzero : (P + B).coeff P.natDegree = 0 := by
    rw [coeff_add, hP.coeff_natDegree, hdeg, hB.coeff_natDegree]
    exact CharTwo.add_self_eq_zero (1 : ZMod 2)
  exact hcoeffne hcoeffzero

/-- **Gallardo–Rahavandrainy Lemma 4.1。** 同次数的互异首一不可约多项式中，
整除关系 `Q ∣ σ(P²)` 与反向的 `P ∣ σ(Q²)` 不能同时成立。 -/
theorem sameDegree_reciprocity {P Q : F2Poly}
    (hP : Irreducible P) (hQ : Irreducible Q)
    (hPM : P.Monic) (hQM : Q.Monic) (hPQ : P ≠ Q)
    (hdeg : P.natDegree = Q.natDegree)
    (hQdiv : Q ∣ geomSum P 2) : ¬ P ∣ geomSum Q 2 := by
  intro hPdiv
  obtain ⟨B, hB⟩ := hPdiv
  have hP0 : P ≠ 0 := hP.ne_zero
  have hQ0 : Q ≠ 0 := hQ.ne_zero
  have hSQ0 : geomSum Q 2 ≠ 0 := geomSum_ne_zero hQ 2
  have hSQm : (geomSum Q 2).Monic := geomSum_monic hQ hQM 2
  have hPB0 : P * B ≠ 0 := by
    intro hzero
    exact hSQ0 (hB.trans hzero)
  have hB0 : B ≠ 0 := by
    intro hzero
    exact hPB0 (by rw [hzero, mul_zero])
  have hPBm : (P * B).Monic := by
    rw [← hB]
    exact hSQm
  have hBM : B.Monic := hPM.of_mul_monic_left hPBm
  have hB' : P * B = Q ^ 2 + Q + 1 := by
    rw [← hB, geomSum_two_eq]
  have hdegEq := congrArg natDegree hB
  rw [natDegree_geomSum hQ hQM 2, natDegree_mul hP0 hB0] at hdegEq
  have hBdeg : B.natDegree = P.natDegree := by omega
  have hPpos : 0 < P.natDegree := natDegree_pos_of_monic_irreducible hP hPM
  have hQnotP : ¬ Q ∣ P := by
    intro hQPdiv
    have hassoc : Associated Q P :=
      (hQ.dvd_irreducible_iff_associated hP).mp hQPdiv
    have hQP : Q = P := eq_of_monic_of_associated hQM hPM hassoc
    exact hPQ hQP.symm
  have hQprime := prime_of_irreducible hQ
  have hQdiv2 : Q ∣ P ^ 2 + P + 1 := by
    simpa only [geomSum_two_eq] using hQdiv
  have hP3 : Q ∣ P ^ 3 + 1 := dvd_pow_three_add_one_of_dvd_geomSum_two hQdiv
  have hPB1eq : P * B + 1 = Q * (Q + 1) := by
    rw [hB']
    calc
      Q ^ 2 + Q + 1 + 1 = Q * (Q + 1) + 2 := by ring
      _ = Q * (Q + 1) := by rw [f2_two_eq_zero]; ring
  have hPB1 : Q ∣ P * B + 1 := by
    rw [hPB1eq]
    exact dvd_mul_right Q (Q + 1)
  have hsumA : Q ∣ (P * B + 1) + (P ^ 3 + 1) := dvd_add hPB1 hP3
  have hprodAeq : (P * B + 1) + (P ^ 3 + 1) = P * (B + P ^ 2) := by
    calc
      (P * B + 1) + (P ^ 3 + 1) = P * (B + P ^ 2) + 2 := by ring
      _ = P * (B + P ^ 2) := by rw [f2_two_eq_zero]; ring
  have hprodA : Q ∣ P * (B + P ^ 2) := by
    rwa [hprodAeq] at hsumA
  rcases hQprime.dvd_or_dvd hprodA with hQP | hA
  · exact hQnotP hQP
  have hP4mul : Q ∣ P * (P ^ 3 + 1) := hP3.mul_left P
  have hP4sum : Q ∣ P * (P ^ 3 + 1) + (P ^ 2 + P + 1) :=
    dvd_add hP4mul hQdiv2
  have hP4eq : P * (P ^ 3 + 1) + (P ^ 2 + P + 1) = P ^ 4 + P ^ 2 + 1 := by
    calc
      P * (P ^ 3 + 1) + (P ^ 2 + P + 1) = P ^ 4 + P ^ 2 + 1 + 2 * P := by ring
      _ = P ^ 4 + P ^ 2 + 1 := by rw [f2_two_eq_zero]; ring
  have hP4 : Q ∣ P ^ 4 + P ^ 2 + 1 := by
    rwa [hP4eq] at hP4sum
  have hAmul : Q ∣ (B + P ^ 2) * ((B + P ^ 2) + 1) :=
    hA.mul_right ((B + P ^ 2) + 1)
  have hB2sum : Q ∣ (B + P ^ 2) * ((B + P ^ 2) + 1) + (P ^ 4 + P ^ 2 + 1) :=
    dvd_add hAmul hP4
  have hB2eq :
      (B + P ^ 2) * ((B + P ^ 2) + 1) + (P ^ 4 + P ^ 2 + 1) =
        B ^ 2 + B + 1 := by
    calc
      (B + P ^ 2) * ((B + P ^ 2) + 1) + (P ^ 4 + P ^ 2 + 1) =
          B ^ 2 + B + 1 + 2 * (B * P ^ 2 + P ^ 4 + P ^ 2) := by ring
      _ = B ^ 2 + B + 1 := by rw [f2_two_eq_zero]; ring
  have hB2 : Q ∣ B ^ 2 + B + 1 := by
    rwa [hB2eq] at hB2sum
  have hfinalSum : Q ∣ (P ^ 2 + P + 1) + (B ^ 2 + B + 1) :=
    dvd_add hQdiv2 hB2
  have hfinalEq :
      (P ^ 2 + P + 1) + (B ^ 2 + B + 1) = (P + B) * (P + B + 1) := by
    calc
      (P ^ 2 + P + 1) + (B ^ 2 + B + 1) =
          (P + B) * (P + B + 1) + 2 * (1 - P * B) := by ring
      _ = (P + B) * (P + B + 1) := by rw [f2_two_eq_zero]; ring
  have hfinalDvd : Q ∣ (P + B) * (P + B + 1) := by
    rwa [hfinalEq] at hfinalSum
  have hlt : (P + B).natDegree < P.natDegree :=
    natDegree_add_lt_of_monic_sameDegree hPM hBM hBdeg.symm hPpos
  have hltOne : (P + B + 1).natDegree < P.natDegree := by
    rw [natDegree_add_one]
    exact hlt
  rcases hQprime.dvd_or_dvd hfinalDvd with hC | hC1
  · have hCzero : P + B = 0 := by
      by_contra hCne
      have hle : Q.natDegree ≤ (P + B).natDegree := natDegree_le_of_dvd hC hCne
      omega
    have hPBeq : P = B := by
      calc
        P = P + (B + B) := by rw [CharTwo.add_self_eq_zero B, add_zero]
        _ = (P + B) + B := by rw [add_assoc]
        _ = B := by rw [hCzero, zero_add]
    have hQPp : Q ∣ P * (P + 1) := by
      have hA' : Q ∣ P + P ^ 2 := by
        rw [← hPBeq] at hA
        exact hA
      rw [show P * (P + 1) = P + P ^ 2 by ring]
      exact hA'
    rcases hQprime.dvd_or_dvd hQPp with hQP | hQP1
    · exact hQnotP hQP
    · have hPmul : Q ∣ P * (P + 1) := hQP1.mul_left P
      have hone : Q ∣ 1 := by
        have hsub := dvd_sub hQdiv2 hPmul
        have heq : (P ^ 2 + P + 1) - P * (P + 1) = 1 := by ring
        rwa [heq] at hsub
      exact hQ.not_isUnit (isUnit_of_dvd_one hone)
  · have hC1zero : P + B + 1 = 0 := by
      by_contra hC1ne
      have hle : Q.natDegree ≤ (P + B + 1).natDegree :=
        natDegree_le_of_dvd hC1 hC1ne
      omega
    have hPB1eq2 : P + B = 1 := by
      calc
        P + B = (P + B + 1) + 1 := by
          rw [add_assoc, CharTwo.add_self_eq_zero (1 : F2Poly), add_zero]
        _ = 1 := by rw [hC1zero, zero_add]
    have hB_eq : B = P + 1 := by
      calc
        B = P + (P + B) := by
          rw [← add_assoc, CharTwo.add_self_eq_zero P, zero_add]
        _ = P + 1 := by rw [hPB1eq2]
    rw [hB_eq] at hB'
    have hF2mul : ∀ a : ZMod 2, a * (a + 1) = 0 := by
      intro a
      fin_cases a <;> decide
    have hF2sum : ∀ a : ZMod 2, a ^ 2 + a + 1 = 1 := by
      intro a
      fin_cases a <;> decide
    have heval := congrArg (fun R : F2Poly => eval (0 : ZMod 2) R) hB'
    have hleft : eval (0 : ZMod 2) (P * (P + 1)) = 0 := by
      rw [eval_mul, eval_add, eval_one]
      exact hF2mul (eval 0 P)
    have hright : eval (0 : ZMod 2) (Q ^ 2 + Q + 1) = 1 := by
      simp only [eval_add, eval_pow, eval_one]
      exact hF2sum (eval 0 Q)
    rw [hleft, hright] at heval
    exact zero_ne_one heval

end

end FormalDerivativeSylvester
