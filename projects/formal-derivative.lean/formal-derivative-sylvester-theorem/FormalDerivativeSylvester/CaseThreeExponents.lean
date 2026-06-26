import FormalDerivativeSylvester.CaseTwoExponents
import FormalDerivativeSylvester.CanadaySquareBound

/-!
# Case 3 的公共指数守恒与次数方程

Case 3 的次数为 `deg P=deg Q<deg R<deg S`。本文件记录四行局部方程的
重数守恒和线性次数恒等式，并证明 `d3≤1`、`d1,d2≤1`，从而由
`2d=d1+d2+d3` 得到 `d=1`。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

variable {P Q R S : F2Poly} {a b c d : ℕ}
variable {hF : P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c) * S ^ (2 * d)) ≠ 0}
variable {b1 c1 d1 a2 c2 d2 a3 b3 d3 a4 b4 c4 : ℕ}

/-- 四行局部方程给出的四个基素位守恒式。 -/
theorem four_exponent_conservation_of_local_eq
    (hPerfect : OddPerfectPolynomial
      (P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c) * S ^ (2 * d))) hF)
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hR : Irreducible R) (hRM : R.Monic)
    (hS : Irreducible S) (hSM : S.Monic)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hPS : P ≠ S)
    (hQR : Q ≠ R) (hQS : Q ≠ S) (hRS : R ≠ S)
    (hEqP : geomSum P (2 * a) = Q ^ b1 * R ^ c1 * S ^ d1)
    (hEqQ : geomSum Q (2 * b) = P ^ a2 * R ^ c2 * S ^ d2)
    (hEqR : geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S ^ d3)
    (hEqS : geomSum S (2 * d) = P ^ a4 * Q ^ b4 * R ^ c4) :
    2 * a = a2 + a3 + a4 ∧ 2 * b = b1 + b3 + b4 ∧
      2 * c = c1 + c2 + c4 ∧ 2 * d = d1 + d2 + d3 := by
  have hconsP := exponent_conservation_P_of_oddPerfect_four_pow
    (2 * a) (2 * b) (2 * c) (2 * d) hPerfect
    hP hPM hQ hQM hR hRM hS hSM
    hPQ hPR hPS hQR hQS hRS
  rw [hEqQ, hEqR, hEqS,
    multiplicity_Q_three_pow hP hPM hR hRM hS hSM hPR hPS hRS a2 c2 d2,
    multiplicity_Q_three_pow hP hPM hQ hQM hS hSM hPQ hPS hQS a3 b3 d3,
    multiplicity_Q_three_pow hP hPM hQ hQM hR hRM hPQ hPR hQR a4 b4 c4] at hconsP
  have hconsQ := exponent_conservation_Q_of_oddPerfect_four_pow
    (2 * a) (2 * b) (2 * c) (2 * d) hPerfect
    hP hPM hQ hQM hR hRM hS hSM
    hPQ hPR hPS hQR hQS hRS
  rw [hEqP, hEqR, hEqS,
    multiplicity_Q_three_pow hQ hQM hR hRM hS hSM hQR hQS hRS b1 c1 d1,
    multiplicity_second_three_pow hP hPM hQ hQM hS hSM hPQ hPS hQS a3 b3 d3,
    multiplicity_second_three_pow hP hPM hQ hQM hR hRM hPQ hPR hQR a4 b4 c4] at hconsQ
  obtain ⟨hconsR, hconsS⟩ := case2_R_S_exponent_conservation
    hPerfect hP hPM hQ hQM hR hRM hS hSM
    hPQ hPR hPS hQR hQS hRS hEqP hEqQ hEqR hEqS
  exact ⟨hconsP, hconsQ, hconsR, hconsS⟩

/-- 消去相同的 `deg Q=deg P` 后，四行局部方程的次数恒等式。 -/
theorem four_natDegree_equations_of_local_eq
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic) (hR : Irreducible R) (hRM : R.Monic)
    (hS : Irreducible S) (hSM : S.Monic)
    (hPQdeg : P.natDegree = Q.natDegree)
    (hEqP : geomSum P (2 * a) = Q ^ b1 * R ^ c1 * S ^ d1)
    (hEqQ : geomSum Q (2 * b) = P ^ a2 * R ^ c2 * S ^ d2)
    (hEqR : geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S ^ d3)
    (hEqS : geomSum S (2 * d) = P ^ a4 * Q ^ b4 * R ^ c4) :
    (2 * a) * P.natDegree = b1 * P.natDegree + c1 * R.natDegree + d1 * S.natDegree ∧
      (2 * b) * P.natDegree = a2 * P.natDegree + c2 * R.natDegree + d2 * S.natDegree ∧
      (2 * c) * R.natDegree = a3 * P.natDegree + b3 * P.natDegree + d3 * S.natDegree ∧
      (2 * d) * S.natDegree = a4 * P.natDegree + b4 * P.natDegree + c4 * R.natDegree := by
  have hdegP := geomSum_eq_three_pow_natDegree hP hPM hQ hR hS hEqP
  have hdegQ := geomSum_eq_three_pow_natDegree hQ hQM hP hR hS hEqQ
  have hdegR := geomSum_eq_three_pow_natDegree hR hRM hP hQ hS hEqR
  have hdegS := geomSum_eq_three_pow_natDegree hS hSM hP hQ hR hEqS
  rw [← hPQdeg] at hdegP hdegQ hdegR hdegS
  exact ⟨hdegP, hdegQ, hdegR, hdegS⟩

/-- **Case 3 的公共结论：** `d=1`，且 `d1+d2+d3=2`；同时保留
`d1,d2,d3≤1` 供 A/B 分支分类。 -/
theorem case3_d_eq_one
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
    (hEqP : geomSum P (2 * a) = Q ^ b1 * R ^ c1 * S ^ d1)
    (hEqQ : geomSum Q (2 * b) = P ^ a2 * R ^ c2 * S ^ d2)
    (hEqR : geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S ^ d3) :
    d = 1 ∧ d1 + d2 + d3 = 2 ∧ d1 ≤ 1 ∧ d2 ≤ 1 ∧ d3 ≤ 1 := by
  have hPbound := exponent_le_one_of_geomSum_eq_three_pow_degree_le
    hP hPM hQ hQM hR hRM hS hSM hPQ hPR hPS
    hPQdeg.le hPRlt.le (by omega) (by omega) hEqP
  have hQRle : Q.natDegree ≤ R.natDegree := by omega
  have hQSle : Q.natDegree ≤ S.natDegree := by omega
  have hQbound := exponent_le_one_of_geomSum_eq_three_pow_degree_le
    hQ hQM hP hPM hR hRM hS hSM
    (fun h => hPQ h.symm) hQR hQS
    hPQdeg.symm.le hQRle hQSle (by omega) hEqQ
  have hd3 : d3 ≤ 1 := by
    by_contra hd3not
    have hd3gt : 1 < d3 := by omega
    have hcan := canaday_third_exponent_bound_of_geomSum_eq_three_pow
      hR hRM hS hSM hRS hc0 hd3gt hEqR
    omega
  have hconsS := exponent_conservation_S_of_oddPerfect_four_pow
    (2 * a) (2 * b) (2 * c) (2 * d) hPerfect
    hP hPM hQ hQM hR hRM hS hSM
    hPQ hPR hPS hQR hQS hRS
  rw [hEqP, hEqQ, hEqR,
    multiplicity_third_three_pow hQ hQM hR hRM hS hSM hQR hQS hRS b1 c1 d1,
    multiplicity_third_three_pow hP hPM hR hRM hS hSM hPR hPS hRS a2 c2 d2,
    multiplicity_third_three_pow hP hPM hQ hQM hS hSM hPQ hPS hQS a3 b3 d3] at hconsS
  have hd : d = 1 := by omega
  have hsum : d1 + d2 + d3 = 2 := by omega
  exact ⟨hd, hsum, hPbound.2.2, hQbound.2.2, hd3⟩

end

end FormalDerivativeSylvester
