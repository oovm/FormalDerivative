import FormalDerivativeSylvester.FourLocalSystem

/-!
# 文献 Case 2 的指数压缩

Case 2 的次数配置为 `deg P = deg Q < deg R = deg S`。
由弱平方因子排斥，`P,Q` 两行的全部右侧指数至多一，`R` 行的 `d3` 与
`S` 行的 `c4` 也至多一。`R,S` 素位的指数守恒分别给出
`2c=c1+c2+c4`、`2d=d1+d2+d3`，故正性迫使 `c=d=1`。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

section Bounds

variable {P Q R S : F2Poly} {a b c d : ℕ}
variable {b1 c1 d1 a2 c2 d2 a3 b3 d3 a4 b4 c4 : ℕ}

/-- Case 2 中四个局部方程的相关右侧指数均不超过一。 -/
theorem case2_local_exponent_bounds
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hR : Irreducible R) (hRM : R.Monic)
    (hS : Irreducible S) (hSM : S.Monic)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hPS : P ≠ S)
    (hQR : Q ≠ R) (hQS : Q ≠ S) (hRS : R ≠ S)
    (hPQdeg : P.natDegree = Q.natDegree)
    (hPRlt : P.natDegree < R.natDegree)
    (hRSdeg : R.natDegree = S.natDegree)
    (ha0 : 0 < a) (hb0 : 0 < b) (hc0 : 0 < c) (hd0 : 0 < d)
    (hEqP : geomSum P (2 * a) = Q ^ b1 * R ^ c1 * S ^ d1)
    (hEqQ : geomSum Q (2 * b) = P ^ a2 * R ^ c2 * S ^ d2)
    (hEqR : geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S ^ d3)
    (hEqS : geomSum S (2 * d) = P ^ a4 * Q ^ b4 * R ^ c4) :
    b1 ≤ 1 ∧ c1 ≤ 1 ∧ d1 ≤ 1 ∧
      a2 ≤ 1 ∧ c2 ≤ 1 ∧ d2 ≤ 1 ∧ d3 ≤ 1 ∧ c4 ≤ 1 := by
  have hPbound := exponent_le_one_of_geomSum_eq_three_pow_degree_le
    hP hPM hQ hQM hR hRM hS hSM hPQ hPR hPS
    hPQdeg.le hPRlt.le (by omega) (by omega) hEqP
  have hQRle : Q.natDegree ≤ R.natDegree := by omega
  have hQSle : Q.natDegree ≤ S.natDegree := by omega
  have hQbound := exponent_le_one_of_geomSum_eq_three_pow_degree_le
    hQ hQM hP hPM hR hRM hS hSM
    (fun h => hPQ h.symm) hQR hQS
    hPQdeg.symm.le hQRle hQSle (by omega) hEqQ
  have hd3 : d3 ≤ 1 :=
    exponent_third_le_one_of_geomSum_eq_three_pow_degree_le
      hR hRM hS hSM hRS hRSdeg.le hc0 hEqR
  have hc4 : c4 ≤ 1 :=
    exponent_third_le_one_of_geomSum_eq_three_pow_degree_le
      hS hSM hR hRM (fun h => hRS h.symm) hRSdeg.symm.le hd0 hEqS
  exact ⟨hPbound.1, hPbound.2.1, hPbound.2.2,
    hQbound.1, hQbound.2.1, hQbound.2.2, hd3, hc4⟩

end Bounds

section Conservation

variable {P Q R S : F2Poly} {a b c d : ℕ}
variable {hF : P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c) * S ^ (2 * d)) ≠ 0}
variable {b1 c1 d1 a2 c2 d2 a3 b3 d3 a4 b4 c4 : ℕ}

/-- Case 2 的 `R,S` 指数守恒方程。 -/
theorem case2_R_S_exponent_conservation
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
    2 * c = c1 + c2 + c4 ∧ 2 * d = d1 + d2 + d3 := by
  have hconsR := exponent_conservation_R_of_oddPerfect_four_pow
    (2 * a) (2 * b) (2 * c) (2 * d) hPerfect
    hP hPM hQ hQM hR hRM hS hSM
    hPQ hPR hPS hQR hQS hRS
  rw [hEqP, hEqQ, hEqS,
    multiplicity_second_three_pow hQ hQM hR hRM hS hSM hQR hQS hRS b1 c1 d1,
    multiplicity_second_three_pow hP hPM hR hRM hS hSM hPR hPS hRS a2 c2 d2,
    multiplicity_third_three_pow hP hPM hQ hQM hR hRM hPQ hPR hQR a4 b4 c4] at hconsR
  have hconsS := exponent_conservation_S_of_oddPerfect_four_pow
    (2 * a) (2 * b) (2 * c) (2 * d) hPerfect
    hP hPM hQ hQM hR hRM hS hSM
    hPQ hPR hPS hQR hQS hRS
  rw [hEqP, hEqQ, hEqR,
    multiplicity_third_three_pow hQ hQM hR hRM hS hSM hQR hQS hRS b1 c1 d1,
    multiplicity_third_three_pow hP hPM hR hRM hS hSM hPR hPS hRS a2 c2 d2,
    multiplicity_third_three_pow hP hPM hQ hQM hS hSM hPQ hPS hQS a3 b3 d3] at hconsS
  exact ⟨hconsR, hconsS⟩

/-- **Case 2 的首个分类结论：** `R,S` 的原指数都是 `2`，且两组
右侧指数各恰有两个一。 -/
theorem case2_c_d_eq_one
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
    (hRSdeg : R.natDegree = S.natDegree)
    (ha0 : 0 < a) (hb0 : 0 < b) (hc0 : 0 < c) (hd0 : 0 < d)
    (hEqP : geomSum P (2 * a) = Q ^ b1 * R ^ c1 * S ^ d1)
    (hEqQ : geomSum Q (2 * b) = P ^ a2 * R ^ c2 * S ^ d2)
    (hEqR : geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S ^ d3)
    (hEqS : geomSum S (2 * d) = P ^ a4 * Q ^ b4 * R ^ c4) :
    c = 1 ∧ d = 1 ∧ c1 + c2 + c4 = 2 ∧ d1 + d2 + d3 = 2 ∧
      c4 ≤ 1 ∧ d3 ≤ 1 := by
  have hbounds := case2_local_exponent_bounds
    hP hPM hQ hQM hR hRM hS hSM
    hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSdeg ha0 hb0 hc0 hd0 hEqP hEqQ hEqR hEqS
  obtain ⟨_, c1le, d1le, _, c2le, d2le, d3le, c4le⟩ := hbounds
  obtain ⟨hconsR, hconsS⟩ := case2_R_S_exponent_conservation
    hPerfect hP hPM hQ hQM hR hRM hS hSM
    hPQ hPR hPS hQR hQS hRS hEqP hEqQ hEqR hEqS
  have hc : c = 1 := by omega
  have hd : d = 1 := by omega
  have hcsum : c1 + c2 + c4 = 2 := by omega
  have hdsum : d1 + d2 + d3 = 2 := by omega
  exact ⟨hc, hd, hcsum, hdsum, c4le, d3le⟩

end Conservation

end

end FormalDerivativeSylvester
