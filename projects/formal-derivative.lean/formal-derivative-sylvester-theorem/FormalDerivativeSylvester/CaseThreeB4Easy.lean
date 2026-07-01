import FormalDerivativeSylvester.CaseThreeBranchClassification

/-!
# Case 3B4* 中 `c1=c2` 的奇偶矛盾

`b1=0,a2=1,d3=0,d1=d2=1`。当 `c1=c2` 时，P/Q 两行次数方程相减得到
`2b=2a+1`，不可能。本文件覆盖 `c1=c2=0` 与 `c1=c2=1`；
`c1≠c2` 的两个混合组合不在此结论中。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

variable {P Q R S : F2Poly} {a b c d : ℕ}
variable {hF : P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c) * S ^ (2 * d)) ≠ 0}
variable {c1 a3 b3 : ℕ}

/-- 3B4* 同 `c1` 的纯次数矛盾。 -/
theorem case3B4_sameC_degree_parity_false
    {δ D E a b c1 : ℕ} (hδ : 0 < δ)
    (hPdeg : 2 * a * δ = c1 * D + E)
    (hQdeg : 2 * b * δ = δ + c1 * D + E) : False := by
  have hEq : 2 * b * δ = δ + 2 * a * δ := by
    rw [hPdeg, hQdeg]
    omega
  have hEq' : 2 * b * δ = (2 * a + 1) * δ := by
    rw [Nat.add_mul, Nat.one_mul]
    exact hEq.trans (by omega)
  have hcancel : 2 * b = 2 * a + 1 := Nat.mul_right_cancel hδ hEq'
  omega

/-- 3B4* 中 `c1=c2=c` 的公共局部系统入口。 -/
theorem no_case3B4_sameC_local_system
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
    (hE1 : geomSum P (2 * a) = R ^ c1 * S)
    (hE2 : geomSum Q (2 * b) = P * R ^ c1 * S)
    (hE3 : geomSum R (2 * c) = P ^ a3 * Q ^ b3) : False := by
  have hEqP : geomSum P (2 * a) = Q ^ 0 * R ^ c1 * S ^ 1 := by simpa using hE1
  have hEqQ : geomSum Q (2 * b) = P ^ 1 * R ^ c1 * S ^ 1 := by simpa using hE2
  have hEqR : geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S ^ 0 := by simpa using hE3
  obtain ⟨_hd, _hdsum, _hd1le, _hd2le, _hd3le⟩ := case3_d_eq_one
    hPerfect hP hPM hQ hQM hR hRM hS hSM
    hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt
    ha0 hb0 hc0 hd0 hEqP hEqQ hEqR
  obtain ⟨hdegP, hdegQ, _hdegR⟩ := three_natDegree_equations_of_local_eq
    hP hPM hQ hQM hR hRM hS hPQdeg hEqP hEqQ hEqR
  have hdegP' : 2 * a * P.natDegree = c1 * R.natDegree + S.natDegree := by
    simpa using hdegP
  have hdegQ' : 2 * b * P.natDegree =
      P.natDegree + c1 * R.natDegree + S.natDegree := by
    simpa using hdegQ
  exact case3B4_sameC_degree_parity_false
    (natDegree_pos_of_monic_irreducible hP hPM) hdegP' hdegQ'

/-- **3B4\* 的 `c1=c2=0` 组合。** -/
theorem no_case3B4_c00_local_system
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
    (hE1 : geomSum P (2 * a) = S)
    (hE2 : geomSum Q (2 * b) = P * S)
    (hE3 : geomSum R (2 * c) = P ^ a3 * Q ^ b3) : False := by
  exact no_case3B4_sameC_local_system
    (c1 := 0) hPerfect hP hPM hQ hQM hR hRM hS hSM
    hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt ha0 hb0 hc0 hd0
    (by simpa using hE1) (by simpa using hE2) hE3

/-- **3B4\* 的 `c1=c2=1` 组合。** -/
theorem no_case3B4_c11_local_system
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
    (hE1 : geomSum P (2 * a) = R * S)
    (hE2 : geomSum Q (2 * b) = P * R * S)
    (hE3 : geomSum R (2 * c) = P ^ a3 * Q ^ b3) : False := by
  exact no_case3B4_sameC_local_system
    (c1 := 1) hPerfect hP hPM hQ hQM hR hRM hS hSM
    hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt ha0 hb0 hc0 hd0
    (by simpa using hE1) (by simpa using hE2) hE3

end

end FormalDerivativeSylvester
