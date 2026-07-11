import FormalDerivativeSylvester.CaseThreeA11
import FormalDerivativeSylvester.CaseThreeA12a
import FormalDerivativeSylvester.CaseThreeA12b
import FormalDerivativeSylvester.CaseThreeA13aFinal
import FormalDerivativeSylvester.CaseThreeA13b
import FormalDerivativeSylvester.CaseThreeA14
import FormalDerivativeSylvester.CaseThreeB1
import FormalDerivativeSylvester.CaseThreeB2a
import FormalDerivativeSylvester.CaseThreeB2b
import FormalDerivativeSylvester.CaseThreeB2cd
import FormalDerivativeSylvester.CaseThreeB3Easy
import FormalDerivativeSylvester.CaseThreeB3cd
import FormalDerivativeSylvester.CaseThreeB4Easy
import FormalDerivativeSylvester.CaseThreeB4Mixed

set_option maxHeartbeats 12800000

/-!
# Case 3 的完整二进制分派

本文件不新增数论论证，只把八个 `(b1,a2,c2)` 组合与 `d3=0/1`
分派到已经审计的排除定理。八个分支各自独立证明，避免一个巨大的
`rcases` 使公共局部上下文反复复制。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

/-- 3A13a 的 P/Q 行次数方程强制 `(c1,d1,d2)=(1,0,1)`。 -/
theorem case3A13a_exponent_classification
    {δ D E a b c1 d1 d2 : ℕ} (hδ : 0 < δ) (ha : 0 < a) (hb : 0 < b)
    (hPdeg : 2 * a * δ = c1 * D + d1 * E)
    (hQdeg : 2 * b * δ = δ + d2 * E)
    (hc1le : c1 ≤ 1) (hdsum : d1 + d2 = 1) : c1 = 1 ∧ d1 = 0 ∧ d2 = 1 := by
  have hd2 : d2 = 1 := by
    by_contra hne
    have hd20 : d2 = 0 := by omega
    rw [hd20, Nat.zero_mul, add_zero] at hQdeg
    have h2b : 2 * b = 1 := by
      apply Nat.mul_right_cancel hδ
      simpa using hQdeg
    omega
  have hd1 : d1 = 0 := by omega
  have hc1 : c1 = 1 := by
    by_contra hne
    have hc10 : c1 = 0 := by omega
    rw [hc10, hd1] at hPdeg
    simp only [Nat.zero_mul, add_zero] at hPdeg
    have h2a : 2 * a = 0 := by
      apply Nat.mul_right_cancel hδ
      simpa using hPdeg
    omega
  exact ⟨hc1, hd1, hd2⟩

variable {P Q R S : F2Poly} {a b c d : ℕ}
variable {hF : P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c) * S ^ (2 * d)) ≠ 0}
variable {b1 c1 d1 a2 c2 d2 a3 b3 d3 a4 b4 c4 : ℕ}

variable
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
  (hE1 : geomSum P (2 * a) = Q ^ b1 * R ^ c1 * S ^ d1)
  (hE2 : geomSum Q (2 * b) = P ^ a2 * R ^ c2 * S ^ d2)
  (hE3 : geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S ^ d3)
  (hE4 : geomSum S (2 * d) = P ^ a4 * Q ^ b4 * R ^ c4)

include hPerfect hP hPM hQ hQM hR hRM hS hSM
  hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt ha0 hb0 hc0 hd0
  hE1 hE2 hE3 hE4

/-- `(b1,a2,c2)=(0,0,0)`：3A11a 或 3B1a/3B1c。 -/
theorem no_case3_000_local_system
    (hdsum : d1 + d2 + d3 = 2) (hd3le : d3 ≤ 1)
    (hc1le : c1 ≤ 1) (hd1le : d1 ≤ 1) (hd2le : d2 ≤ 1)
    (hfixed : b1 = 0 ∧ a2 = 0 ∧ c2 = 0) : False := by
  obtain ⟨hb1, ha2, hc2⟩ := hfixed
  rw [hb1] at hE1
  rw [ha2, hc2] at hE2
  simp only [pow_zero, pow_one, one_mul, mul_one] at hE1 hE2
  by_cases hd30 : d3 = 0
  · obtain ⟨hd1, hd2⟩ := case3B_d3_eq_zero hd30 hd1le hd2le hdsum
    exact no_case3B1_c01_local_system (c1 := c1) (c2 := 0)
      hPerfect hP hPM hQ hQM hR hRM hS hSM
      hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt ha0 hb0 hc0 hd0
      (by omega) (Or.inl rfl)
      (by rw [hE1, hd1]; simp) (by rw [hE2, hd2]; simp)
      (show geomSum R (2 * c) = P ^ a3 * Q ^ b3 from by rw [hE3, hd30]; simp) hE4
  · have hd31 : d3 = 1 := by omega
    exact no_case3A11_c01_local_system (c2 := 0)
      hPerfect hP hPM hQ hQM hR hRM hS hSM
      hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt ha0 hb0 hc0 hd0
      (Or.inl rfl) (by simpa using hE1) (by simpa using hE2)
      (show geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S from by rw [hE3, hd31]; simp) hE4

/-- `(b1,a2,c2)=(0,0,1)`：3A11b 或 3B1b/3B1d。 -/
theorem no_case3_001_local_system
    (hdsum : d1 + d2 + d3 = 2) (hd3le : d3 ≤ 1)
    (hc1le : c1 ≤ 1) (hd1le : d1 ≤ 1) (hd2le : d2 ≤ 1)
    (hfixed : b1 = 0 ∧ a2 = 0 ∧ c2 = 1) : False := by
  obtain ⟨hb1, ha2, hc2⟩ := hfixed
  rw [hb1] at hE1
  rw [ha2, hc2] at hE2
  simp only [pow_zero, pow_one, one_mul, mul_one] at hE1 hE2
  by_cases hd30 : d3 = 0
  · obtain ⟨hd1, hd2⟩ := case3B_d3_eq_zero hd30 hd1le hd2le hdsum
    exact no_case3B1_c01_local_system (c1 := c1) (c2 := 1)
      hPerfect hP hPM hQ hQM hR hRM hS hSM
      hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt ha0 hb0 hc0 hd0
      (by omega) (Or.inr rfl)
      (by rw [hE1, hd1]; simp) (by rw [hE2, hd2]; simp)
      (show geomSum R (2 * c) = P ^ a3 * Q ^ b3 from by rw [hE3, hd30]; simp) hE4
  · have hd31 : d3 = 1 := by omega
    exact no_case3A11_c01_local_system (c2 := 1)
      hPerfect hP hPM hQ hQM hR hRM hS hSM
      hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt ha0 hb0 hc0 hd0
      (Or.inr rfl) (by simpa using hE1) (by simpa using hE2)
      (show geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S from by rw [hE3, hd31]; simp) hE4

/-- `(b1,a2,c2)=(1,1,0)`：3A12a 或 3B2a/3B2c。 -/
theorem no_case3_110_local_system
    (hdsum : d1 + d2 + d3 = 2) (hd3le : d3 ≤ 1)
    (hc1le : c1 ≤ 1) (hd1le : d1 ≤ 1) (hd2le : d2 ≤ 1)
    (hfixed : b1 = 1 ∧ a2 = 1 ∧ c2 = 0) : False := by
  obtain ⟨hb1, ha2, hc2⟩ := hfixed
  rw [hb1] at hE1
  rw [ha2, hc2] at hE2
  simp only [pow_zero, pow_one, one_mul, mul_one] at hE1 hE2
  by_cases hd30 : d3 = 0
  · obtain ⟨hd1, hd2⟩ := case3B_d3_eq_zero hd30 hd1le hd2le hdsum
    have hE1S : geomSum P (2 * a) = Q * R ^ c1 * S := by
      rw [hE1, hd1]; simp
    have hE2S : geomSum Q (2 * b) = P * S := by
      rw [hE2, hd2]; simp
    have hE30 : geomSum R (2 * c) = P ^ a3 * Q ^ b3 := by
      rw [hE3, hd30]; simp
    rcases Nat.lt_or_ge c1 1 with hc1lt | hc1ge
    · have hc10 : c1 = 0 := by omega
      rw [hc10] at hE1S
      exact no_case3B2a_local_system
        hPerfect hP hPM hQ hQM hR hRM hS hSM
        hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt ha0 hb0 hc0 hd0
        (by simpa using hE1S) hE2S hE30 hE4
    · have hc11 : c1 = 1 := by omega
      rw [hc11] at hE1S
      exact no_case3B2c_local_system
        hPerfect hP hPM hQ hQM hR hRM hS hSM
        hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt ha0 hb0 hc0 hd0
        (by simpa using hE1S) hE2S hE30 hE4
  · have hd31 : d3 = 1 := by omega
    exact no_case3A12a_binary_local_system
      hPerfect hP hPM hQ hQM hR hRM hS hSM
      hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt ha0 hb0 hc0 hd0
      hE1 hE2 (show geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S from by rw [hE3, hd31]; simp) hE4

/-- `(b1,a2,c2)=(1,1,1)`：3A12b 或 3B2d/3B2b。 -/
theorem no_case3_111_local_system
    (hdsum : d1 + d2 + d3 = 2) (hd3le : d3 ≤ 1)
    (hc1le : c1 ≤ 1) (hd1le : d1 ≤ 1) (hd2le : d2 ≤ 1)
    (hfixed : b1 = 1 ∧ a2 = 1 ∧ c2 = 1) : False := by
  obtain ⟨hb1, ha2, hc2⟩ := hfixed
  rw [hb1] at hE1
  rw [ha2, hc2] at hE2
  simp only [pow_zero, pow_one, one_mul, mul_one] at hE1 hE2
  by_cases hd30 : d3 = 0
  · obtain ⟨hd1, hd2⟩ := case3B_d3_eq_zero hd30 hd1le hd2le hdsum
    have hE1S : geomSum P (2 * a) = Q * R ^ c1 * S := by
      rw [hE1, hd1]; simp
    have hE2S : geomSum Q (2 * b) = P * R * S := by
      rw [hE2, hd2]; simp
    have hE30 : geomSum R (2 * c) = P ^ a3 * Q ^ b3 := by
      rw [hE3, hd30]; simp
    rcases Nat.lt_or_ge c1 1 with hc1lt | hc1ge
    · have hc10 : c1 = 0 := by omega
      rw [hc10] at hE1S
      exact no_case3B2d_local_system
        hPerfect hP hPM hQ hQM hR hRM hS hSM
        hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt ha0 hb0 hc0 hd0
        (by simpa using hE1S) hE2S hE30 hE4
    · have hc11 : c1 = 1 := by omega
      rw [hc11] at hE1S
      exact no_case3B2b_local_system
        hPerfect hP hPM hQ hQM hR hRM hS hSM
        hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt ha0 hb0 hc0 hd0
        (by simpa using hE1S) hE2S hE30 hE4
  · have hd31 : d3 = 1 := by omega
    exact no_case3A12b_binary_local_system
      hPerfect hP hPM hQ hQM hR hRM hS hSM
      hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt ha0 hb0 hc0 hd0
      hE1 hE2 (show geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S from by rw [hE3, hd31]; simp) hE4

/-- `(b1,a2,c2)=(0,1,0)`：3A13a 或 3B4 的 c00/mixed 分支。 -/
theorem no_case3_010_local_system
    (hdsum : d1 + d2 + d3 = 2) (hd3le : d3 ≤ 1)
    (hc1le : c1 ≤ 1) (hd1le : d1 ≤ 1) (hd2le : d2 ≤ 1)
    (hfixed : b1 = 0 ∧ a2 = 1 ∧ c2 = 0) : False := by
  obtain ⟨hb1, ha2, hc2⟩ := hfixed
  rw [hb1] at hE1
  rw [ha2, hc2] at hE2
  simp only [pow_zero, pow_one, one_mul, mul_one] at hE1 hE2
  by_cases hd30 : d3 = 0
  · obtain ⟨hd1, hd2⟩ := case3B_d3_eq_zero hd30 hd1le hd2le hdsum
    have hE30 : geomSum R (2 * c) = P ^ a3 * Q ^ b3 := by
      rw [hE3, hd30]; simp
    have hE1S : geomSum P (2 * a) = R ^ c1 * S := by
      rw [hE1, hd1]; simp
    have hE2S : geomSum Q (2 * b) = P * S := by
      rw [hE2, hd2]; simp
    by_cases hc10 : c1 = 0
    · rw [hc10] at hE1S
      exact no_case3B4_c00_local_system
        hPerfect hP hPM hQ hQM hR hRM hS hSM
        hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt ha0 hb0 hc0 hd0
        (by simpa using hE1S) hE2S hE30
    · have hc11 : c1 = 1 := by omega
      rw [hc11] at hE1S
      exact no_case3B4_mixedC_local_system (c1 := 1) (c2 := 0)
        hPerfect hP hPM hQ hQM hR hRM hS hSM
        hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt ha0 hb0 hc0 hd0
        (by omega) (by simpa using hE1S) (by rw [hE2, hd2]; simp) hE30 hE4
  · have hd31 : d3 = 1 := by omega
    have hEqP : geomSum P (2 * a) = Q ^ 0 * R ^ c1 * S ^ d1 := by
      simpa using hE1
    have hEqQ : geomSum Q (2 * b) = P ^ 1 * R ^ 0 * S ^ d2 := by
      simpa using hE2
    have hEqR : geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S ^ 1 := by
      rw [hE3, hd31]
    have hdegP : (2 * a) * P.natDegree = c1 * R.natDegree + d1 * S.natDegree := by
      have h := (three_natDegree_equations_of_local_eq hP hPM hQ hQM hR hRM hS
        hPQdeg hEqP hEqQ hEqR).1
      simpa using h
    have hdegQ : (2 * b) * P.natDegree = P.natDegree + d2 * S.natDegree := by
      have h := (three_natDegree_equations_of_local_eq hP hPM hQ hQM hR hRM hS
        hPQdeg hEqP hEqQ hEqR).2.1
      simpa using h
    obtain ⟨hc1, hd1, hd2⟩ := case3A13a_exponent_classification
      (natDegree_pos_of_monic_irreducible hP hPM) ha0 hb0 hdegP hdegQ hc1le (by omega)
    have hE1norm : geomSum P (2 * a) = R ^ c1 * S ^ d1 := by simpa using hE1
    have hE2norm : geomSum Q (2 * b) = P * S ^ d2 := by simpa using hE2
    have hE3norm : geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S := by
      rw [hE3, hd31]
      simp
    obtain ⟨hE1R, ha3zero, _hd⟩ := case3A13a_normalize
      hPerfect hP hPM hQ hQM hR hRM hS hSM
      hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt ha0 hb0 hc0 hd0
      hE1norm hE2norm hE3norm hE4 hc1 hd1 hd2
    have hE2PS : geomSum Q (2 * b) = P * S := by
      rw [hE2, hd2]
      simp
    have hE3Q : geomSum R (2 * c) = Q ^ b3 * S := by
      rw [hE3, hd31, ha3zero]
      simp
    exact no_case3A13a_local_system
      hPerfect hP hPM hQ hQM hR hRM hS hSM
      hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt ha0 hb0 hc0 hd0
      hE1R hE2PS hE3Q hE4

/-- `(b1,a2,c2)=(0,1,1)`：3A13b 或 3B4 的 c11/mixed 分支。 -/
theorem no_case3_011_local_system
    (hdsum : d1 + d2 + d3 = 2) (hd3le : d3 ≤ 1)
    (hc1le : c1 ≤ 1) (hd1le : d1 ≤ 1) (hd2le : d2 ≤ 1)
    (hfixed : b1 = 0 ∧ a2 = 1 ∧ c2 = 1) : False := by
  obtain ⟨hb1, ha2, hc2⟩ := hfixed
  rw [hb1] at hE1
  rw [ha2, hc2] at hE2
  simp only [pow_zero, pow_one, one_mul, mul_one] at hE1 hE2
  by_cases hd30 : d3 = 0
  · obtain ⟨hd1, hd2⟩ := case3B_d3_eq_zero hd30 hd1le hd2le hdsum
    have hE30 : geomSum R (2 * c) = P ^ a3 * Q ^ b3 := by
      rw [hE3, hd30]; simp
    have hE1S : geomSum P (2 * a) = R ^ c1 * S := by
      rw [hE1, hd1]; simp
    have hE2S : geomSum Q (2 * b) = P * R * S := by
      rw [hE2, hd2]; simp
    by_cases hc11 : c1 = 1
    · rw [hc11] at hE1S
      exact no_case3B4_c11_local_system
        hPerfect hP hPM hQ hQM hR hRM hS hSM
        hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt ha0 hb0 hc0 hd0
        (by simpa using hE1S) (by simpa using hE2S) hE30
    · have hc10 : c1 = 0 := by omega
      rw [hc10] at hE1S
      exact no_case3B4_mixedC_local_system (c1 := 0) (c2 := 1)
        hPerfect hP hPM hQ hQM hR hRM hS hSM
        hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt ha0 hb0 hc0 hd0
        (by omega) (by simpa using hE1S) (by rw [hE2, hd2]; simp) hE30 hE4
  · have hd31 : d3 = 1 := by omega
    exact no_case3A13b_local_system
      hPerfect hP hPM hQ hQM hR hRM hS hSM
      hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt ha0 hb0 hc0 hd0
      hE1 hE2 (show geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S from by rw [hE3, hd31]; simp) hE4

/-- `(b1,a2,c2)=(1,0,0)`：3A14a 或 3B3a/3B3c。 -/
theorem no_case3_100_local_system
    (hdsum : d1 + d2 + d3 = 2) (hd3le : d3 ≤ 1)
    (hc1le : c1 ≤ 1) (hd1le : d1 ≤ 1) (hd2le : d2 ≤ 1)
    (hfixed : b1 = 1 ∧ a2 = 0 ∧ c2 = 0) : False := by
  obtain ⟨hb1, ha2, hc2⟩ := hfixed
  rw [hb1] at hE1
  rw [ha2, hc2] at hE2
  simp only [pow_zero, pow_one, one_mul, mul_one] at hE1 hE2
  by_cases hd30 : d3 = 0
  · obtain ⟨hd1, hd2⟩ := case3B_d3_eq_zero hd30 hd1le hd2le hdsum
    have hE1S : geomSum P (2 * a) = Q * R ^ c1 * S := by
      rw [hE1, hd1]; simp
    have hE2S : geomSum Q (2 * b) = S := by
      rw [hE2, hd2]; simp
    have hE30 : geomSum R (2 * c) = P ^ a3 * Q ^ b3 := by
      rw [hE3, hd30]; simp
    rcases Nat.lt_or_ge c1 1 with hc1lt | hc1ge
    · have hc10 : c1 = 0 := by omega
      rw [hc10] at hE1S
      exact no_case3B3a_local_system
        hPerfect hP hPM hQ hQM hR hRM hS hSM
        hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt ha0 hb0 hc0 hd0
        (by simpa using hE1S) hE2S hE30
    · have hc11 : c1 = 1 := by omega
      rw [hc11] at hE1S
      exact no_case3B3c_local_system
        hPerfect hP hPM hQ hQM hR hRM hS hSM
        hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt ha0 hb0 hc0 hd0
        (by simpa using hE1S) hE2S hE30 hE4
  · have hd31 : d3 = 1 := by omega
    exact no_case3A14a_local_system
      hPerfect hP hPM hQ hQM hR hRM hS hSM
      hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt ha0 hb0 hc0 hd0
      hE1 hE2 (show geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S from by rw [hE3, hd31]; simp) hE4

/-- `(b1,a2,c2)=(1,0,1)`：3A14b 或 3B3d/3B3b。 -/
theorem no_case3_101_local_system
    (hdsum : d1 + d2 + d3 = 2) (hd3le : d3 ≤ 1)
    (hc1le : c1 ≤ 1) (hd1le : d1 ≤ 1) (hd2le : d2 ≤ 1)
    (hfixed : b1 = 1 ∧ a2 = 0 ∧ c2 = 1) : False := by
  obtain ⟨hb1, ha2, hc2⟩ := hfixed
  rw [hb1] at hE1
  rw [ha2, hc2] at hE2
  simp only [pow_zero, pow_one, one_mul, mul_one] at hE1 hE2
  by_cases hd30 : d3 = 0
  · obtain ⟨hd1, hd2⟩ := case3B_d3_eq_zero hd30 hd1le hd2le hdsum
    have hE1S : geomSum P (2 * a) = Q * R ^ c1 * S := by
      rw [hE1, hd1]; simp
    have hE2S : geomSum Q (2 * b) = R * S := by
      rw [hE2, hd2]; simp
    have hE30 : geomSum R (2 * c) = P ^ a3 * Q ^ b3 := by
      rw [hE3, hd30]; simp
    rcases Nat.lt_or_ge c1 1 with hc1lt | hc1ge
    · have hc10 : c1 = 0 := by omega
      rw [hc10] at hE1S
      exact no_case3B3d_local_system
        hPerfect hP hPM hQ hQM hR hRM hS hSM
        hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt ha0 hb0 hc0 hd0
        (by simpa using hE1S) hE2S hE30 hE4
    · have hc11 : c1 = 1 := by omega
      rw [hc11] at hE1S
      exact no_case3B3b_local_system
        hPerfect hP hPM hQ hQM hR hRM hS hSM
        hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt ha0 hb0 hc0 hd0
        (by simpa using hE1S) hE2S hE30
  · have hd31 : d3 = 1 := by omega
    exact no_case3A14b_local_system
      hPerfect hP hPM hQ hQM hR hRM hS hSM
      hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt ha0 hb0 hc0 hd0
      hE1 hE2 (show geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S from by rw [hE3, hd31]; simp) hE4

/-- **Case 3 全部局部系统的统一排除。** -/
theorem no_case3_local_system : False := by
  have hcommon := case3_common_branch_data hPerfect
    hP hPM hQ hQM hR hRM hS hSM
    hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt ha0 hb0 hc0 hd0 hE1 hE2 hE3
  obtain ⟨_hd, hdsum, hd3le, hb1le, hc1le, hd1le, ha2le, hc2le, hd2le⟩ := hcommon
  have hcls := case3_binary_triple_classification hb1le ha2le hc2le
  rcases hcls with
    ⟨hb1, ha2, hc2⟩ | ⟨hb1, ha2, hc2⟩ |
    ⟨hb1, ha2, hc2⟩ | ⟨hb1, ha2, hc2⟩ |
    ⟨hb1, ha2, hc2⟩ | ⟨hb1, ha2, hc2⟩ |
    ⟨hb1, ha2, hc2⟩ | ⟨hb1, ha2, hc2⟩
  · exact no_case3_000_local_system hPerfect hP hPM hQ hQM hR hRM hS hSM
      hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt ha0 hb0 hc0 hd0
      hE1 hE2 hE3 hE4 hdsum hd3le hc1le hd1le hd2le ⟨hb1, ha2, hc2⟩
  · exact no_case3_001_local_system hPerfect hP hPM hQ hQM hR hRM hS hSM
      hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt ha0 hb0 hc0 hd0
      hE1 hE2 hE3 hE4 hdsum hd3le hc1le hd1le hd2le ⟨hb1, ha2, hc2⟩
  · exact no_case3_110_local_system hPerfect hP hPM hQ hQM hR hRM hS hSM
      hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt ha0 hb0 hc0 hd0
      hE1 hE2 hE3 hE4 hdsum hd3le hc1le hd1le hd2le ⟨hb1, ha2, hc2⟩
  · exact no_case3_111_local_system hPerfect hP hPM hQ hQM hR hRM hS hSM
      hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt ha0 hb0 hc0 hd0
      hE1 hE2 hE3 hE4 hdsum hd3le hc1le hd1le hd2le ⟨hb1, ha2, hc2⟩
  · exact no_case3_010_local_system hPerfect hP hPM hQ hQM hR hRM hS hSM
      hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt ha0 hb0 hc0 hd0
      hE1 hE2 hE3 hE4 hdsum hd3le hc1le hd1le hd2le ⟨hb1, ha2, hc2⟩
  · exact no_case3_011_local_system hPerfect hP hPM hQ hQM hR hRM hS hSM
      hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt ha0 hb0 hc0 hd0
      hE1 hE2 hE3 hE4 hdsum hd3le hc1le hd1le hd2le ⟨hb1, ha2, hc2⟩
  · exact no_case3_100_local_system hPerfect hP hPM hQ hQM hR hRM hS hSM
      hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt ha0 hb0 hc0 hd0
      hE1 hE2 hE3 hE4 hdsum hd3le hc1le hd1le hd2le ⟨hb1, ha2, hc2⟩
  · exact no_case3_101_local_system hPerfect hP hPM hQ hQM hR hRM hS hSM
      hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt ha0 hb0 hc0 hd0
      hE1 hE2 hE3 hE4 hdsum hd3le hc1le hd1le hd2le ⟨hb1, ha2, hc2⟩

end

end FormalDerivativeSylvester
