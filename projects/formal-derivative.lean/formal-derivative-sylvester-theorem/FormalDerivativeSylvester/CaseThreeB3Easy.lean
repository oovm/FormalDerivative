import FormalDerivativeSylvester.CaseThreeBranchClassification

/-!
# Case 3B3a/3B3b 的次数奇偶矛盾

这两个分支都有 `b1=1,a2=0,d3=0`，且 `c1=c2`（同为零或同为一）。
因此 P/Q 两行次数方程中的 `c1 deg R` 与 `c2 deg R` 相消，得到
`2a=2b+1`，矛盾。这里不处理 `c1≠c2` 的 3B3c/3B3d。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

variable {P Q R S : F2Poly} {a b c d : ℕ}
variable {hF : P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c) * S ^ (2 * d)) ≠ 0}
variable {c1 d1 d2 a3 b3 d3 a4 b4 c4 : ℕ}

/-- 3B3a/3B3b 的纯次数矛盾。 -/
theorem case3B3ab_degree_parity_false
    {δ D E a b c1 : ℕ} (hδ : 0 < δ)
    (hPdeg : 2 * a * δ = δ + c1 * D + E)
    (hQdeg : 2 * b * δ = c1 * D + E) : False := by
  have hEq : 2 * a * δ = δ + 2 * b * δ := by
    rw [hPdeg, hQdeg]
    omega
  have hEq' : 2 * a * δ = (2 * b + 1) * δ := by
    rw [Nat.add_mul, Nat.one_mul]
    exact hEq.trans (by omega)
  have hcancel : 2 * a = 2 * b + 1 := Nat.mul_right_cancel hδ hEq'
  omega

/-- 3B3a/3B3b 的公共局部系统入口。 -/
theorem no_case3B3ab_local_system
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
    (_hc1 : c1 = 0 ∨ c1 = 1)
    (hE1 : geomSum P (2 * a) = Q * R ^ c1 * S)
    (hE2 : geomSum Q (2 * b) = R ^ c1 * S)
    (hE3 : geomSum R (2 * c) = P ^ a3 * Q ^ b3) : False := by
  have hEqP : geomSum P (2 * a) = Q ^ 1 * R ^ c1 * S ^ 1 := by simpa using hE1
  have hEqQ : geomSum Q (2 * b) = P ^ 0 * R ^ c1 * S ^ 1 := by simpa using hE2
  have hEqR : geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S ^ 0 := by simpa using hE3
  obtain ⟨_hd, _hdsum, _hd1le, _hd2le, _hd3le⟩ := case3_d_eq_one
    hPerfect hP hPM hQ hQM hR hRM hS hSM
    hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt
    ha0 hb0 hc0 hd0 hEqP hEqQ hEqR
  obtain ⟨hdegP, hdegQ, _hdegR⟩ := three_natDegree_equations_of_local_eq
    hP hPM hQ hQM hR hRM hS hPQdeg hEqP hEqQ hEqR
  have hdegP' : 2 * a * P.natDegree =
      P.natDegree + c1 * R.natDegree + S.natDegree := by
    simpa using hdegP
  have hdegQ' : 2 * b * P.natDegree = c1 * R.natDegree + S.natDegree := by
    simpa using hdegQ
  exact case3B3ab_degree_parity_false
    (natDegree_pos_of_monic_irreducible hP hPM) hdegP' hdegQ'

/-- **Case 3B3a：** `c1=c2=0`。 -/
theorem no_case3B3a_local_system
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
    (hE1 : geomSum P (2 * a) = Q * S)
    (hE2 : geomSum Q (2 * b) = S)
    (hE3 : geomSum R (2 * c) = P ^ a3 * Q ^ b3) : False := by
  exact no_case3B3ab_local_system
    (c1 := 0) hPerfect hP hPM hQ hQM hR hRM hS hSM
    hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt ha0 hb0 hc0 hd0
    (Or.inl rfl) (by simpa using hE1) (by simpa using hE2) hE3

/-- **Case 3B3b：** `c1=c2=1`。 -/
theorem no_case3B3b_local_system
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
    (hE1 : geomSum P (2 * a) = Q * R * S)
    (hE2 : geomSum Q (2 * b) = R * S)
    (hE3 : geomSum R (2 * c) = P ^ a3 * Q ^ b3) : False := by
  exact no_case3B3ab_local_system
    (c1 := 1) hPerfect hP hPM hQ hQM hR hRM hS hSM
    hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt ha0 hb0 hc0 hd0
    (Or.inr rfl) (by simpa using hE1) (by simpa using hE2) hE3

end

end FormalDerivativeSylvester
