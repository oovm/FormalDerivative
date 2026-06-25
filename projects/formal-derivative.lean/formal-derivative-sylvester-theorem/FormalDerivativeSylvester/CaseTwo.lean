import FormalDerivativeSylvester.CaseTwoExponents
import FormalDerivativeSylvester.CaseTwoLargeRow

/-!
# 文献 Case 2 的完整排除

次数配置为 `deg P=deg Q<deg R=deg S`。先由指数守恒得到 `c=d=1`。
若 `c4=0`，则 `S` 行不含 `R`，被 `no_geomSum_two_eq_two_pow_of_degree_lt`
排除；若 `d3=0`，同理排除 `R` 行。故只剩 `c4=d3=1`，即
`S ∣ σ(R²)` 且 `R ∣ σ(S²)`，违反同度互除排斥。
-/

namespace FormalDerivativeSylvester

open Polynomial UniqueFactorizationMonoid

noncomputable section

section LocalSystem

variable {P Q R S : F2Poly} {a b c d : ℕ}
variable {hF : P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c) * S ^ (2 * d)) ≠ 0}
variable {b1 c1 d1 a2 c2 d2 a3 b3 d3 a4 b4 c4 : ℕ}

/-- **Case 2 的四局部方程矛盾。** -/
theorem no_case2_local_system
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
    (hEqS : geomSum S (2 * d) = P ^ a4 * Q ^ b4 * R ^ c4) : False := by
  obtain ⟨hc, hd, _hcSum, _hdSum, hc4le, hd3le⟩ := case2_c_d_eq_one
    hPerfect hP hPM hQ hQM hR hRM hS hSM
    hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSdeg
    ha0 hb0 hc0 hd0 hEqP hEqQ hEqR hEqS
  have hEqR2 : geomSum R 2 = P ^ a3 * Q ^ b3 * S ^ d3 := by
    simpa [hc] using hEqR
  have hEqS2 : geomSum S 2 = P ^ a4 * Q ^ b4 * R ^ c4 := by
    simpa [hd] using hEqS
  have hPSlt : P.natDegree < S.natDegree := by omega
  by_cases hc40 : c4 = 0
  · have hEqS0 : geomSum S 2 = P ^ a4 * Q ^ b4 := by
      rw [hEqS2, hc40, pow_zero, mul_one]
    exact no_geomSum_two_eq_two_pow_of_degree_lt
      hP hPM hQ hQM hS hSM hPQdeg hPSlt hEqS0
  · have hc41 : c4 = 1 := by omega
    by_cases hd30 : d3 = 0
    · have hEqR0 : geomSum R 2 = P ^ a3 * Q ^ b3 := by
        rw [hEqR2, hd30, pow_zero, mul_one]
      exact no_geomSum_two_eq_two_pow_of_degree_lt
        hP hPM hQ hQM hR hRM hPQdeg hPRlt hEqR0
    · have hd31 : d3 = 1 := by omega
      have hSdivR : S ∣ geomSum R 2 := by
        rw [hEqR2, hd31, pow_one]
        exact ⟨P ^ a3 * Q ^ b3, by ring⟩
      have hRdivS : R ∣ geomSum S 2 := by
        rw [hEqS2, hc41, pow_one]
        exact ⟨P ^ a4 * Q ^ b4, by ring⟩
      have hnot := sameDegree_reciprocity
        hR hS hRM hSM hRS hRSdeg hSdivR
      exact hnot hRdivS

/-- 从四素幂奇完全候选直接取出局部系统并排除 Case 2。 -/
theorem no_degreeSplit_four_pow_oddPerfect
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
    (ha0 : 0 < a) (hb0 : 0 < b) (hc0 : 0 < c) (hd0 : 0 < d) : False := by
  obtain ⟨b1, c1, d1, a2, c2, d2, a3, b3, d3, a4, b4, c4,
    hEqP, hEqQ, hEqR, hEqS⟩ := exists_four_local_equations
      hPerfect hP hPM hQ hQM hR hRM hS hSM
      hPQ hPR hPS hQR hQS hRS
  exact no_case2_local_system
    hPerfect hP hPM hQ hQM hR hRM hS hSM
    hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSdeg
    ha0 hb0 hc0 hd0 hEqP hEqQ hEqR hEqS

/-- 由四个素位确实整除候选恢复指数为正偶数，再排除 Case 2。 -/
theorem no_degreeSplit_four_pow_oddPerfect_of_dvd
    {P Q R S : F2Poly} {A B C D : ℕ}
    {hF : P ^ A * (Q ^ B * R ^ C * S ^ D) ≠ 0}
    (hPerfect : OddPerfectPolynomial (P ^ A * (Q ^ B * R ^ C * S ^ D)) hF)
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hR : Irreducible R) (hRM : R.Monic)
    (hS : Irreducible S) (hSM : S.Monic)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hPS : P ≠ S)
    (hQR : Q ≠ R) (hQS : Q ≠ S) (hRS : R ≠ S)
    (hPQdeg : P.natDegree = Q.natDegree)
    (hPRlt : P.natDegree < R.natDegree)
    (hRSdeg : R.natDegree = S.natDegree)
    (hPdvd : P ∣ P ^ A * (Q ^ B * R ^ C * S ^ D))
    (hQdvd : Q ∣ P ^ A * (Q ^ B * R ^ C * S ^ D))
    (hRdvd : R ∣ P ^ A * (Q ^ B * R ^ C * S ^ D))
    (hSdvd : S ∣ P ^ A * (Q ^ B * R ^ C * S ^ D)) : False := by
  have hPfin : FiniteMultiplicity P (P ^ A * (Q ^ B * R ^ C * S ^ D)) :=
    FiniteMultiplicity.of_not_isUnit (prime_of_irreducible hP).not_isUnit hF
  have hQfin : FiniteMultiplicity Q (P ^ A * (Q ^ B * R ^ C * S ^ D)) :=
    FiniteMultiplicity.of_not_isUnit (prime_of_irreducible hQ).not_isUnit hF
  have hRfin : FiniteMultiplicity R (P ^ A * (Q ^ B * R ^ C * S ^ D)) :=
    FiniteMultiplicity.of_not_isUnit (prime_of_irreducible hR).not_isUnit hF
  have hSfin : FiniteMultiplicity S (P ^ A * (Q ^ B * R ^ C * S ^ D)) :=
    FiniteMultiplicity.of_not_isUnit (prime_of_irreducible hS).not_isUnit hF
  have hmassoc : P ^ A * Q ^ B * R ^ C * S ^ D =
      P ^ A * (Q ^ B * R ^ C * S ^ D) := by ring
  have hApos : 0 < A := by
    have hpos := multiplicity_pos_of_dvd hPdvd hPfin
    rw [← hmassoc] at hpos
    rwa [multiplicity_P_four_pow hP hPM hQ hQM hR hRM hS hSM
      hPQ hPR hPS A B C D] at hpos
  have hBpos : 0 < B := by
    have hpos := multiplicity_pos_of_dvd hQdvd hQfin
    rwa [multiplicity_Q_four_pow hP hPM hQ hQM hR hRM hS hSM
      hPQ hPR hPS hQR hQS hRS A B C D] at hpos
  have hCpos : 0 < C := by
    have hpos := multiplicity_pos_of_dvd hRdvd hRfin
    rwa [multiplicity_R_four_pow hP hPM hQ hQM hR hRM hS hSM
      hPQ hPR hPS hQR hQS hRS A B C D] at hpos
  have hDpos : 0 < D := by
    have hpos := multiplicity_pos_of_dvd hSdvd hSfin
    rwa [multiplicity_S_four_pow hP hPM hQ hQM hR hRM hS hSM
      hPQ hPR hPS hQR hQS hRS A B C D] at hpos
  have hAeven := oddPerfect_multiplicity_even hPerfect hP
  rw [← hmassoc, multiplicity_P_four_pow hP hPM hQ hQM hR hRM hS hSM
    hPQ hPR hPS A B C D] at hAeven
  have hBeven := oddPerfect_multiplicity_even hPerfect hQ
  rw [multiplicity_Q_four_pow hP hPM hQ hQM hR hRM hS hSM
    hPQ hPR hPS hQR hQS hRS A B C D] at hBeven
  have hCeven := oddPerfect_multiplicity_even hPerfect hR
  rw [multiplicity_R_four_pow hP hPM hQ hQM hR hRM hS hSM
    hPQ hPR hPS hQR hQS hRS A B C D] at hCeven
  have hDeven := oddPerfect_multiplicity_even hPerfect hS
  rw [multiplicity_S_four_pow hP hPM hQ hQM hR hRM hS hSM
    hPQ hPR hPS hQR hQS hRS A B C D] at hDeven
  obtain ⟨a, haA⟩ := hAeven
  obtain ⟨b, hbB⟩ := hBeven
  obtain ⟨c, hcC⟩ := hCeven
  obtain ⟨d, hdD⟩ := hDeven
  have hAeq : A = 2 * a := by omega
  have hBeq : B = 2 * b := by omega
  have hCeq : C = 2 * c := by omega
  have hDeq : D = 2 * d := by omega
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := by omega
  have hc0 : 0 < c := by omega
  have hd0 : 0 < d := by omega
  let G := P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c) * S ^ (2 * d))
  have hFG : P ^ A * (Q ^ B * R ^ C * S ^ D) = G := by
    simp only [G, ← hAeq, ← hBeq, ← hCeq, ← hDeq]
  have hG0 : G ≠ 0 := fun hz => hF (hFG.trans hz)
  have hPerfectG : OddPerfectPolynomial G hG0 := hPerfect.cast hFG
  exact no_degreeSplit_four_pow_oddPerfect hPerfectG
    hP hPM hQ hQM hR hRM hS hSM
    hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSdeg ha0 hb0 hc0 hd0

/-- **Case 2 的规范支撑入口。** 支撑恰为 `{P,Q,R,S}`，且
`deg P=deg Q<deg R=deg S` 时不存在奇完全多项式。 -/
theorem no_degreeSplit_four_support_oddPerfect
    {F : F2Poly} (hF0 : F ≠ 0) (hPerfect : OddPerfectPolynomial F hF0)
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hR : Irreducible R) (hRM : R.Monic)
    (hS : Irreducible S) (hSM : S.Monic)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hPS : P ≠ S)
    (hQR : Q ≠ R) (hQS : Q ≠ S) (hRS : R ≠ S)
    (hsupport : primeSupport F = {P, Q, R, S})
    (hPQdeg : P.natDegree = Q.natDegree)
    (hPRlt : P.natDegree < R.natDegree)
    (hRSdeg : R.natDegree = S.natDegree) : False := by
  have hsubset : ∀ X ∈ normalizedFactors F, X = P ∨ X = Q ∨ X = R ∨ X = S := by
    intro X hX
    have hXcomp : X ∈ primeSupport F := mem_primeSupport.mpr hX
    rw [hsupport] at hXcomp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hXcomp
    exact hXcomp
  obtain ⟨A, B, C, D, hFpow⟩ := eq_four_pow_of_support_subset
    hP hPM hQ hQM hR hRM hS hSM
    hPQ hPR hPS hQR hQS hRS hF0 hPerfect.monic hsubset
  have hPcomp : P ∈ primeSupport F := by rw [hsupport]; simp
  have hQcomp : Q ∈ primeSupport F := by rw [hsupport]; simp
  have hRcomp : R ∈ primeSupport F := by rw [hsupport]; simp
  have hScomp : S ∈ primeSupport F := by rw [hsupport]; simp
  have hPmem := mem_primeSupport.mp hPcomp
  have hQmem := mem_primeSupport.mp hQcomp
  have hRmem := mem_primeSupport.mp hRcomp
  have hSmem := mem_primeSupport.mp hScomp
  have hG0 : P ^ A * (Q ^ B * R ^ C * S ^ D) ≠ 0 := by
    intro hz
    exact hF0 (hFpow.trans hz)
  have hPerfectG : OddPerfectPolynomial (P ^ A * (Q ^ B * R ^ C * S ^ D)) hG0 :=
    hPerfect.cast hFpow
  have hPdvd : P ∣ P ^ A * (Q ^ B * R ^ C * S ^ D) := by
    rw [← hFpow]
    exact dvd_of_mem_normalizedFactors hPmem
  have hQdvd : Q ∣ P ^ A * (Q ^ B * R ^ C * S ^ D) := by
    rw [← hFpow]
    exact dvd_of_mem_normalizedFactors hQmem
  have hRdvd : R ∣ P ^ A * (Q ^ B * R ^ C * S ^ D) := by
    rw [← hFpow]
    exact dvd_of_mem_normalizedFactors hRmem
  have hSdvd : S ∣ P ^ A * (Q ^ B * R ^ C * S ^ D) := by
    rw [← hFpow]
    exact dvd_of_mem_normalizedFactors hSmem
  exact no_degreeSplit_four_pow_oddPerfect_of_dvd hPerfectG
    hP hPM hQ hQM hR hRM hS hSM
    hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSdeg
    hPdvd hQdvd hRdvd hSdvd

end LocalSystem

end

end FormalDerivativeSylvester
