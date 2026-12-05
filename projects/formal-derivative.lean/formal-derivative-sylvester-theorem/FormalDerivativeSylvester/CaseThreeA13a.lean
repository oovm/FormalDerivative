import FormalDerivativeSylvester.CaseThreeA13aArithmetic
import FormalDerivativeSylvester.CaseThreeDerivativeGaps
import FormalDerivativeSylvester.Lemma24Applications
import FormalDerivativeSylvester.ModPContradictions

set_option maxHeartbeats 6400000

/-!
# Case 3A13a 的公共化简

`b1=0, a2=1, c2=0`，故 `σ(P^{2a})=R^{c1}S^{d1}`。
文献 3A 与次数顺序迫使 `c1=1,d1=0`，于是 `E1: σ(P^{2a})=R`。
Lemma 2.4 再给出 `a3=0`。本文件先记录这些公共事实及 `c=1` 前的次数消元；
`a=1` 的最终模 `P` 矛盾由 `ModPContradictions` 提供。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

variable {P Q R S : F2Poly} {a b c d : ℕ}
variable {hF : P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c) * S ^ (2 * d)) ≠ 0}
variable {c1 d1 d2 a3 b3 a4 b4 c4 : ℕ}

/-- 3A13a 的 `E1=R` 标准化及 `a3=0`。 -/
theorem case3A13a_normalize
    (hPerfect : OddPerfectPolynomial
      (P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c) * S ^ (2 * d))) hF)
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hR : Irreducible R) (hRM : R.Monic)
    (hS : Irreducible S) (hSM : S.Monic)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hPS : P ≠ S)
    (hQR : Q ≠ R) (hQS : Q ≠ S) (hRS : R ≠ S)
    (hPQdeg : P.natDegree = Q.natDegree)
    (hPRlt : P.natDegree < R.natDegree)
    (hRSlt : R.natDegree < S.natDegree)
    (ha0 : 0 < a) (hb0 : 0 < b) (hc0 : 0 < c) (hd0 : 0 < d)
    (hE1 : geomSum P (2 * a) = R ^ c1 * S ^ d1)
    (hE2 : geomSum Q (2 * b) = P * S ^ d2)
    (hE3 : geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S)
    (hE4 : geomSum S (2 * d) = P ^ a4 * Q ^ b4 * R ^ c4)
    (hc1 : c1 = 1) (hd1 : d1 = 0) (hd2 : d2 = 1) :
    geomSum P (2 * a) = R ∧ a3 = 0 ∧ d = 1 := by
  have hEqP : geomSum P (2 * a) = Q ^ 0 * R ^ c1 * S ^ d1 := by simpa using hE1
  have hEqQ : geomSum Q (2 * b) = P ^ 1 * R ^ 0 * S ^ d2 := by simpa using hE2
  have hEqR : geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S ^ 1 := by simpa using hE3
  obtain ⟨hd, _hsum, _hd1le, _hd2le, _hd3⟩ := case3_d_eq_one
    hPerfect hP hPM hQ hQM hR hRM hS hSM
    hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt ha0 hb0 hc0 hd0 hEqP hEqQ hEqR
  have hE1R : geomSum P (2 * a) = R := by
    rw [hE1, hc1, hd1]
    simp
  have ha3zero := a3_eq_zero_of_geomSum_P_eq_R hP ha0 hE1R hEqR
  exact ⟨hE1R, ha3zero, hd⟩

/-- 3A13a 在 `E1=R`、`a3=0` 后的完整数值约化。

返回 `d=1`、全部五个指数值以及代入后的四行局部方程。这里只完成数值链；
`a>1` 时最后一个方程所触发的专门导数排除仍未完成。 -/
theorem case3A13a_reduced_system
    (hPerfect : OddPerfectPolynomial
      (P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c) * S ^ (2 * d))) hF)
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hR : Irreducible R) (hRM : R.Monic)
    (hS : Irreducible S) (hSM : S.Monic)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hPS : P ≠ S)
    (hQR : Q ≠ R) (hQS : Q ≠ S) (hRS : R ≠ S)
    (hPQdeg : P.natDegree = Q.natDegree)
    (hPRlt : P.natDegree < R.natDegree)
    (hRSlt : R.natDegree < S.natDegree)
    (ha0 : 0 < a) (hb0 : 0 < b) (hc0 : 0 < c) (hd0 : 0 < d)
    (hE1 : geomSum P (2 * a) = R)
    (hE2 : geomSum Q (2 * b) = P * S)
    (hE3 : geomSum R (2 * c) = Q ^ b3 * S)
    (hE4 : geomSum S (2 * d) = P ^ a4 * Q ^ b4 * R ^ c4) :
    d = 1 ∧ b = a + 1 ∧ c = 1 ∧ b4 = 3 ∧
      b3 = 2 * a - 1 ∧ a4 = 2 * a - 1 ∧ c4 = 1 ∧
      geomSum P (2 * a) = R ∧
      geomSum Q (2 * (a + 1)) = P * S ∧
      geomSum R 2 = Q ^ (2 * a - 1) * S ∧
      geomSum S 2 = P ^ (2 * a - 1) * Q ^ 3 * R := by
  have hEqP : geomSum P (2 * a) = Q ^ 0 * R ^ 1 * S ^ 0 := by simpa using hE1
  have hEqQ : geomSum Q (2 * b) = P ^ 1 * R ^ 0 * S ^ 1 := by simpa using hE2
  have hEqR : geomSum R (2 * c) = P ^ 0 * Q ^ b3 * S ^ 1 := by simpa using hE3
  obtain ⟨hd, _hdsum, _hd1, _hd2, _hd3⟩ := case3_d_eq_one
    hPerfect hP hPM hQ hQM hR hRM hS hSM
    hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt ha0 hb0 hc0 hd0
    hEqP hEqQ hEqR
  have hEqS0 : geomSum S (2 * d) = P ^ a4 * Q ^ b4 * R ^ c4 := hE4
  have hEqS : geomSum S 2 = P ^ a4 * Q ^ b4 * R ^ c4 := by simpa [hd] using hE4
  obtain ⟨hconsP, hconsQ, hconsR, _hconsS⟩ :=
    four_exponent_conservation_of_local_eq
      hPerfect hP hPM hQ hQM hR hRM hS hSM
      hPQ hPR hPS hQR hQS hRS hEqP hEqQ hEqR hEqS0
  have hconsP' : 2 * a = 1 + a4 := by simpa using hconsP
  have hconsQ' : 2 * b = b3 + b4 := by simpa using hconsQ
  have hconsR' : 2 * c = 1 + c4 := by simpa using hconsR
  obtain ⟨hdegP, hdegQ, hdegR, hdegS⟩ :=
    four_natDegree_equations_of_local_eq
      hP hPM hQ hQM hR hRM hS hSM hPQdeg hEqP hEqQ hEqR hEqS0
  have hdegQ' : (2 * b) * P.natDegree = P.natDegree + S.natDegree := by
    simpa [hPQdeg] using hdegQ
  have hdegR' : (2 * c) * R.natDegree = b3 * P.natDegree + S.natDegree := by
    simpa using hdegR

  let δ := P.natDegree
  have hδ : 0 < δ := natDegree_pos_of_monic_irreducible hP hPM
  have hdegP0 : (2 * a) * P.natDegree = R.natDegree := by simpa using hdegP
  have hDδ : R.natDegree = 2 * a * δ := by
    dsimp [δ]
    exact hdegP0.symm
  have hbForm : 2 * b = (2 * b - 1) + 1 := by omega
  have hEδ : S.natDegree = (2 * b - 1) * δ := by
    have hdeg : (2 * b) * δ = δ + S.natDegree := by simpa [δ] using hdegQ'
    rw [hbForm, Nat.add_mul, Nat.one_mul] at hdeg
    omega
  have hDE : 2 * a * δ < (2 * b - 1) * δ := by
    rw [← hDδ, ← hEδ]
    exact hRSlt

  have hSdeg : 2 * ((2 * b - 1) * δ) =
      (a4 + b4) * δ + c4 * (2 * a * δ) := by
    have hdeg : (2 * d) * S.natDegree =
        a4 * P.natDegree + b4 * P.natDegree + c4 * R.natDegree := hdegS
    rw [hd] at hdeg
    simp only [Nat.mul_one] at hdeg
    rw [hEδ, hDδ] at hdeg
    calc
      2 * ((2 * b - 1) * δ) =
          a4 * δ + b4 * δ + c4 * (2 * a * δ) := by simpa [δ] using hdeg
      _ = (a4 + b4) * δ + c4 * (2 * a * δ) := by rw [Nat.add_mul]
  have hder : (c4 - 1) * (2 * a * δ) + ((a4 + b4) - 2) * δ <
      (2 * b - 1) * δ := by
    have hgen := case3_general_derivative_gap
      hS hSM hP hQ hR hPQdeg hEqS
    simpa [δ, hDδ, hEδ] using hgen
  have hRdeg : 2 * c * (2 * a * δ) = b3 * δ + (2 * b - 1) * δ := by
    calc
      2 * c * (2 * a * δ) = (2 * c) * R.natDegree := by rw [hDδ]
      _ = b3 * P.natDegree + S.natDegree := hdegR'
      _ = b3 * δ + (2 * b - 1) * δ := by simp only [hEδ, δ]

  obtain ⟨hb, hc, hb4, hb3, ha4, hc4⟩ := case3A13a_exponent_arithmetic
    hδ ha0 hb0 hc0 hDE hSdeg hder hconsP' hconsQ' hconsR' hRdeg

  have hE2' : geomSum Q (2 * (a + 1)) = P * S := by
    rw [← hb]
    exact hE2
  have hE3' : geomSum R 2 = Q ^ (2 * a - 1) * S := by
    rw [show 2 * c = 2 by omega, hb3] at hE3
    exact hE3
  have hE4' : geomSum S 2 = P ^ (2 * a - 1) * Q ^ 3 * R := by
    rw [ha4, hb4, hc4] at hEqS
    simpa using hEqS
  exact ⟨hd, hb, hc, hb4, hb3, ha4, hc4, hE1, hE2', hE3', hE4'⟩

end

end FormalDerivativeSylvester
