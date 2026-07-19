import FormalDerivativeSylvester.FourSupportRepresentatives

/-!
# 指定五支撑点的正半偶指数表示

五个首一不可约支撑点的规范因子表由各自的出现次数唯一确定。
多项式首一性消去乘积公式中的单位；`multiplicity_eq_count_normalizedFactors`
再把正性和偶性直接读成这些计数的正性与偶性。
-/

namespace FormalDerivativeSylvester

open Polynomial UniqueFactorizationMonoid Multiset

noncomputable section

variable {P Q R S T F : F2Poly}

/-- 规范支撑只含五个互异首一不可约因子时，多项式是这五个素幂的乘积。 -/
theorem eq_five_pow_of_support_subset
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hR : Irreducible R) (hRM : R.Monic)
    (hS : Irreducible S) (hSM : S.Monic)
    (hT : Irreducible T) (hTM : T.Monic)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hPS : P ≠ S) (hPT : P ≠ T)
    (hQR : Q ≠ R) (hQS : Q ≠ S) (hQT : Q ≠ T)
    (hRS : R ≠ S) (hRT : R ≠ T) (hST : S ≠ T)
    (hF0 : F ≠ 0) (hFM : F.Monic)
    (hsupport : ∀ X ∈ normalizedFactors F,
      X = P ∨ X = Q ∨ X = R ∨ X = S ∨ X = T) :
    ∃ a b c d e : ℕ,
      F = P ^ a * (Q ^ b * R ^ c * S ^ d * T ^ e) ∧
      a = count P (normalizedFactors F) ∧ b = count Q (normalizedFactors F) ∧
      c = count R (normalizedFactors F) ∧ d = count S (normalizedFactors F) ∧
      e = count T (normalizedFactors F) := by
  let a := count P (normalizedFactors F)
  let b := count Q (normalizedFactors F)
  let c := count R (normalizedFactors F)
  let d := count S (normalizedFactors F)
  let e := count T (normalizedFactors F)
  have hrep : normalizedFactors F =
      replicate a P + replicate b Q + replicate c R + replicate d S + replicate e T := by
    apply Multiset.ext.mpr
    intro X
    by_cases hXP : X = P
    · subst X
      have hQP : Q ≠ P := fun h => hPQ h.symm
      have hRP : R ≠ P := fun h => hPR h.symm
      have hSP : S ≠ P := fun h => hPS h.symm
      have hTP : T ≠ P := fun h => hPT h.symm
      simp [a, b, c, d, e, count_add, count_replicate, hQP, hRP, hSP, hTP]
    · by_cases hXQ : X = Q
      · subst X
        have hRQ : R ≠ Q := fun h => hQR h.symm
        have hSQ : S ≠ Q := fun h => hQS h.symm
        have hTQ : T ≠ Q := fun h => hQT h.symm
        simp [a, b, c, d, e, count_add, count_replicate, hPQ, hRQ, hSQ, hTQ]
      · by_cases hXR : X = R
        · subst X
          have hSR : S ≠ R := fun h => hRS h.symm
          have hTR : T ≠ R := fun h => hRT h.symm
          simp [a, b, c, d, e, count_add, count_replicate,
            hPR, hQR, hSR, hTR]
        · by_cases hXS : X = S
          · subst X
            have hTS : T ≠ S := fun h => hST h.symm
            simp [a, b, c, d, e, count_add, count_replicate,
              hPS, hQS, hRS, hTS]
          · by_cases hXT : X = T
            · subst X
              simp [a, b, c, d, e, count_add, count_replicate,
                hPT, hQT, hRT, hST]
            · have hnot : X ∉ normalizedFactors F := by
                intro hmem
                rcases hsupport X hmem with h | h | h | h | h
                · exact hXP h
                · exact hXQ h
                · exact hXR h
                · exact hXS h
                · exact hXT h
              have hPX : P ≠ X := fun h => hXP h.symm
              have hQX : Q ≠ X := fun h => hXQ h.symm
              have hRX : R ≠ X := fun h => hXR h.symm
              have hSX : S ≠ X := fun h => hXS h.symm
              have hTX : T ≠ X := fun h => hXT h.symm
              rw [count_eq_zero.mpr hnot]
              simp [a, b, c, d, e, count_add, count_replicate,
                hPX, hQX, hRX, hSX, hTX]
  have hlead := leadingCoeff_mul_prod_normalizedFactors F
  rw [hFM.leadingCoeff, C_1, one_mul, hrep, prod_add, prod_add, prod_add, prod_add,
    prod_replicate, prod_replicate, prod_replicate, prod_replicate, prod_replicate] at hlead
  refine ⟨a, b, c, d, e, ?_⟩
  have hpow : P ^ a * Q ^ b * R ^ c * S ^ d * T ^ e =
      P ^ a * (Q ^ b * R ^ c * S ^ d * T ^ e) := by ring
  exact ⟨hlead.symm.trans hpow, rfl, rfl, rfl, rfl, rfl⟩

/-- 指定五支撑点的正半偶指数表示。 -/
theorem exists_even_five_pow_of_support
    (hF0 : F ≠ 0) (hPerfect : OddPerfectPolynomial F hF0)
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hR : Irreducible R) (hRM : R.Monic)
    (hS : Irreducible S) (hSM : S.Monic)
    (hT : Irreducible T) (hTM : T.Monic)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hPS : P ≠ S) (hPT : P ≠ T)
    (hQR : Q ≠ R) (hQS : Q ≠ S) (hQT : Q ≠ T)
    (hRS : R ≠ S) (hRT : R ≠ T) (hST : S ≠ T)
    (hsupport : primeSupport F = {P, Q, R, S, T}) :
    ∃ a b c d e : ℕ,
      F = P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c) * S ^ (2 * d) * T ^ (2 * e)) ∧
      0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e := by
  have hmem : ∀ Y ∈ normalizedFactors F,
      Y = P ∨ Y = Q ∨ Y = R ∨ Y = S ∨ Y = T := by
    intro Y hY
    have hYs : Y ∈ primeSupport F := mem_primeSupport.mpr hY
    rw [hsupport] at hYs
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hYs
  obtain ⟨A, B, C, D, E, hFpow, hAcount, hBcount, hCcount, hDcount, hEcount⟩ :=
    eq_five_pow_of_support_subset
    hP hPM hQ hQM hR hRM hS hSM hT hTM
    hPQ hPR hPS hPT hQR hQS hQT hRS hRT hST hF0 hPerfect.monic hmem
  have hcountP : multiplicity P F = A := by
    rw [multiplicity_eq_count_normalizedFactors hP, hPM.normalize_eq_self]
    exact hAcount.symm
  have hcountQ : multiplicity Q F = B := by
    rw [multiplicity_eq_count_normalizedFactors hQ, hQM.normalize_eq_self]
    exact hBcount.symm
  have hcountR : multiplicity R F = C := by
    rw [multiplicity_eq_count_normalizedFactors hR, hRM.normalize_eq_self]
    exact hCcount.symm
  have hcountS : multiplicity S F = D := by
    rw [multiplicity_eq_count_normalizedFactors hS, hSM.normalize_eq_self]
    exact hDcount.symm
  have hcountT : multiplicity T F = E := by
    rw [multiplicity_eq_count_normalizedFactors hT, hTM.normalize_eq_self]
    exact hEcount.symm
  have hPmem : P ∈ normalizedFactors F := mem_primeSupport.mp (by rw [hsupport]; simp)
  have hQmem : Q ∈ normalizedFactors F := mem_primeSupport.mp (by rw [hsupport]; simp)
  have hRmem : R ∈ normalizedFactors F := mem_primeSupport.mp (by rw [hsupport]; simp)
  have hSmem : S ∈ normalizedFactors F := mem_primeSupport.mp (by rw [hsupport]; simp)
  have hTmem : T ∈ normalizedFactors F := mem_primeSupport.mp (by rw [hsupport]; simp)
  have hposP : 0 < multiplicity P F := multiplicity_pos_of_dvd
    (dvd_of_mem_normalizedFactors hPmem)
    (FiniteMultiplicity.of_not_isUnit (prime_of_irreducible hP).not_isUnit hF0)
  have hposQ : 0 < multiplicity Q F := multiplicity_pos_of_dvd
    (dvd_of_mem_normalizedFactors hQmem)
    (FiniteMultiplicity.of_not_isUnit (prime_of_irreducible hQ).not_isUnit hF0)
  have hposR : 0 < multiplicity R F := multiplicity_pos_of_dvd
    (dvd_of_mem_normalizedFactors hRmem)
    (FiniteMultiplicity.of_not_isUnit (prime_of_irreducible hR).not_isUnit hF0)
  have hposS : 0 < multiplicity S F := multiplicity_pos_of_dvd
    (dvd_of_mem_normalizedFactors hSmem)
    (FiniteMultiplicity.of_not_isUnit (prime_of_irreducible hS).not_isUnit hF0)
  have hposT : 0 < multiplicity T F := multiplicity_pos_of_dvd
    (dvd_of_mem_normalizedFactors hTmem)
    (FiniteMultiplicity.of_not_isUnit (prime_of_irreducible hT).not_isUnit hF0)
  have hApos : 0 < A := hcountP ▸ hposP
  have hBpos : 0 < B := hcountQ ▸ hposQ
  have hCpos : 0 < C := hcountR ▸ hposR
  have hDpos : 0 < D := hcountS ▸ hposS
  have hEpos : 0 < E := hcountT ▸ hposT
  have hPeven := oddPerfect_multiplicity_even hPerfect hP
  have hQeven := oddPerfect_multiplicity_even hPerfect hQ
  have hReven := oddPerfect_multiplicity_even hPerfect hR
  have hSeven := oddPerfect_multiplicity_even hPerfect hS
  have hTeven := oddPerfect_multiplicity_even hPerfect hT
  rw [hcountP] at hPeven
  rw [hcountQ] at hQeven
  rw [hcountR] at hReven
  rw [hcountS] at hSeven
  rw [hcountT] at hTeven
  obtain ⟨a, hA2⟩ := hPeven
  obtain ⟨b, hB2⟩ := hQeven
  obtain ⟨c, hC2⟩ := hReven
  obtain ⟨d, hD2⟩ := hSeven
  obtain ⟨e, hE2⟩ := hTeven
  refine ⟨a, b, c, d, e, ?_, by omega, by omega, by omega, by omega, by omega⟩
  rw [hA2, hB2, hC2, hD2, hE2] at hFpow
  simpa [Nat.two_mul] using hFpow

end

end FormalDerivativeSylvester
