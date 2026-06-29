import FormalDerivativeSylvester.FourPrimeCaseOne

/-!
# 四素因子候选的四行局部 Euler 系统

把四个原指数预先写成 `2*a, 2*b, 2*c, 2*d`。完全性的乘积公式分别说明
每个 `geomSum` 只由另外三个素位的幂组成。本文件只负责取出这十二个右侧
指数及四个等式，不附加任何次数配置，因而可在 Case 2、Case 3 中复用。
-/

namespace FormalDerivativeSylvester

open Polynomial UniqueFactorizationMonoid

noncomputable section

/-- 四素幂奇完全候选的四个局部几何和均分解为其余三个素幂。 -/
theorem exists_four_local_equations
    {P Q R S : F2Poly} {a b c d : ℕ}
    {hF : P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c) * S ^ (2 * d)) ≠ 0}
    (hPerfect : OddPerfectPolynomial
      (P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c) * S ^ (2 * d))) hF)
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hR : Irreducible R) (hRM : R.Monic)
    (hS : Irreducible S) (hSM : S.Monic)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hPS : P ≠ S)
    (hQR : Q ≠ R) (hQS : Q ≠ S) (hRS : R ≠ S) :
    ∃ b1 c1 d1 a2 c2 d2 a3 b3 d3 a4 b4 c4 : ℕ,
      geomSum P (2 * a) = Q ^ b1 * R ^ c1 * S ^ d1 ∧
      geomSum Q (2 * b) = P ^ a2 * R ^ c2 * S ^ d2 ∧
      geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S ^ d3 ∧
      geomSum S (2 * d) = P ^ a4 * Q ^ b4 * R ^ c4 := by
  obtain ⟨b1, c1, d1, hEqP⟩ :=
    exists_geomSum_eq_three_pow_of_oddPerfect_four_pow
      (2 * a) (2 * b) (2 * c) (2 * d) hPerfect
      hP hPM hQ hQM hR hRM hS hSM
      hPQ hPR hPS hQR hQS hRS

  let GQ := Q ^ (2 * b) * (P ^ (2 * a) * R ^ (2 * c) * S ^ (2 * d))
  have hFGQ : P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c) * S ^ (2 * d)) = GQ := by
    ring
  have hGQ0 : GQ ≠ 0 := fun hz => hF (hFGQ.trans hz)
  have hPerfectQ : OddPerfectPolynomial GQ hGQ0 := hPerfect.cast hFGQ
  obtain ⟨a2, c2, d2, hEqQ⟩ :=
    exists_geomSum_eq_three_pow_of_oddPerfect_four_pow
      (2 * b) (2 * a) (2 * c) (2 * d) hPerfectQ
      hQ hQM hP hPM hR hRM hS hSM
      (fun h => hPQ h.symm) hQR hQS hPR hPS hRS

  let GR := R ^ (2 * c) * (P ^ (2 * a) * Q ^ (2 * b) * S ^ (2 * d))
  have hFGR : P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c) * S ^ (2 * d)) = GR := by
    ring
  have hGR0 : GR ≠ 0 := fun hz => hF (hFGR.trans hz)
  have hPerfectR : OddPerfectPolynomial GR hGR0 := hPerfect.cast hFGR
  obtain ⟨a3, b3, d3, hEqR⟩ :=
    exists_geomSum_eq_three_pow_of_oddPerfect_four_pow
      (2 * c) (2 * a) (2 * b) (2 * d) hPerfectR
      hR hRM hP hPM hQ hQM hS hSM
      (fun h => hPR h.symm) (fun h => hQR h.symm) hRS
      hPQ hPS hQS

  let GS := S ^ (2 * d) * (P ^ (2 * a) * Q ^ (2 * b) * R ^ (2 * c))
  have hFGS : P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c) * S ^ (2 * d)) = GS := by
    ring
  have hGS0 : GS ≠ 0 := fun hz => hF (hFGS.trans hz)
  have hPerfectS : OddPerfectPolynomial GS hGS0 := hPerfect.cast hFGS
  obtain ⟨a4, b4, c4, hEqS⟩ :=
    exists_geomSum_eq_three_pow_of_oddPerfect_four_pow
      (2 * d) (2 * a) (2 * b) (2 * c) hPerfectS
      hS hSM hP hPM hQ hQM hR hRM
      (fun h => hPS h.symm) (fun h => hQS h.symm) (fun h => hRS h.symm)
      hPQ hPR hQR

  exact ⟨b1, c1, d1, a2, c2, d2, a3, b3, d3, a4, b4, c4,
    hEqP, hEqQ, hEqR, hEqS⟩

/-- 四个素位均整除候选时，四个原指数都是正偶数；返回它们的正半指数。 -/
theorem exists_pos_half_exponents_of_four_dvd
    {P Q R S : F2Poly} {A B C D : ℕ}
    {hF : P ^ A * (Q ^ B * R ^ C * S ^ D) ≠ 0}
    (hPerfect : OddPerfectPolynomial (P ^ A * (Q ^ B * R ^ C * S ^ D)) hF)
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hR : Irreducible R) (hRM : R.Monic)
    (hS : Irreducible S) (hSM : S.Monic)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hPS : P ≠ S)
    (hQR : Q ≠ R) (hQS : Q ≠ S) (hRS : R ≠ S)
    (hPdvd : P ∣ P ^ A * (Q ^ B * R ^ C * S ^ D))
    (hQdvd : Q ∣ P ^ A * (Q ^ B * R ^ C * S ^ D))
    (hRdvd : R ∣ P ^ A * (Q ^ B * R ^ C * S ^ D))
    (hSdvd : S ∣ P ^ A * (Q ^ B * R ^ C * S ^ D)) :
    ∃ a b c d : ℕ, A = 2 * a ∧ B = 2 * b ∧ C = 2 * c ∧ D = 2 * d ∧
      0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d := by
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
  refine ⟨a, b, c, d, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

/-- 四支撑奇完全多项式的标准偶指数幂表示，四个半指数均为正。 -/
theorem exists_even_four_pow_of_card
    {F : F2Poly} (hF0 : F ≠ 0)
    (hPerfect : OddPerfectPolynomial F hF0)
    (hcard : (primeSupport F).card = 4) :
    ∃ P Q R S : F2Poly, ∃ a b c d : ℕ,
      F = P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c) * S ^ (2 * d)) ∧
      0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      P ≠ Q ∧ P ≠ R ∧ P ≠ S ∧ Q ≠ R ∧ Q ≠ S ∧ R ≠ S ∧
      P.Monic ∧ Q.Monic ∧ R.Monic ∧ S.Monic ∧
      Irreducible P ∧ Irreducible Q ∧ Irreducible R ∧ Irreducible S := by
  obtain ⟨P, Q, R, S, A, B, C, D, hFpow, hPQ, hPR, hPS, hQR, hQS, hRS,
    hPM, hQM, hRM, hSM, hPirr, hQirr, hRirr, hSirr,
    hPmem, hQmem, hRmem, hSmem⟩ :=
    exists_four_pow_of_card_primeSupport_eq_four hF0 hPerfect.monic hcard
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
  obtain ⟨a, b, c, d, hA, hB, hC, hD, ha0, hb0, hc0, hd0⟩ :=
    exists_pos_half_exponents_of_four_dvd hPerfectG
      hPirr hPM hQirr hQM hRirr hRM hSirr hSM
      hPQ hPR hPS hQR hQS hRS hPdvd hQdvd hRdvd hSdvd
  refine ⟨P, Q, R, S, a, b, c, d, ?_, ha0, hb0, hc0, hd0,
    hPQ, hPR, hPS, hQR, hQS, hRS, hPM, hQM, hRM, hSM,
    hPirr, hQirr, hRirr, hSirr⟩
  rw [hFpow, hA, hB, hC, hD]

end

end FormalDerivativeSylvester
