import FormalDerivativeSylvester.FourLocalSystem
import FormalDerivativeSylvester.FourPrimeSupport

/-!
# 指定四支撑点的素幂表示

`exists_even_four_pow_of_card` 会重新枚举四个因子。次数分类已经给出
`P,Q,R,S` 时，重新枚举会造成不必要的顺序传输。本文件直接从
`primeSupport F={P,Q,R,S}` 与四个首一不可约条件构造同一组点的正半偶指数。
-/

namespace FormalDerivativeSylvester

open Polynomial UniqueFactorizationMonoid

noncomputable section

variable {P Q R S X F : F2Poly}

/-- 支撑点同时给出不可约性、首一性和整除性。 -/
theorem prime_data_of_mem_primeSupport (hF0 : F ≠ 0)
    (hX : X ∈ primeSupport F) : Irreducible X ∧ X.Monic ∧ X ∣ F := by
  have hnorm := (Polynomial.mem_normalizedFactors_iff hF0).mp (mem_primeSupport.mp hX)
  exact ⟨hnorm.1, hnorm.2.1, hnorm.2.2⟩

/-- 指定四支撑点的正半偶指数表示。 -/
theorem exists_even_four_pow_of_support
    (hF0 : F ≠ 0) (hPerfect : OddPerfectPolynomial F hF0)
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hR : Irreducible R) (hRM : R.Monic)
    (hS : Irreducible S) (hSM : S.Monic)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hPS : P ≠ S)
    (hQR : Q ≠ R) (hQS : Q ≠ S) (hRS : R ≠ S)
    (hsupport : primeSupport F = {P, Q, R, S}) :
    ∃ a b c d : ℕ,
      F = P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c) * S ^ (2 * d)) ∧
      0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d := by
  have hmem : ∀ Y ∈ normalizedFactors F, Y = P ∨ Y = Q ∨ Y = R ∨ Y = S := by
    intro Y hY
    have hYs : Y ∈ primeSupport F := mem_primeSupport.mpr hY
    rw [hsupport] at hYs
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hYs
  obtain ⟨A, B, C, D, hFpow⟩ := eq_four_pow_of_support_subset
    hP hPM hQ hQM hR hRM hS hSM hPQ hPR hPS hQR hQS hRS hF0 hPerfect.monic hmem
  have hG0 : P ^ A * (Q ^ B * R ^ C * S ^ D) ≠ 0 := by
    rw [← hFpow]
    exact hF0
  have hPerfectG : OddPerfectPolynomial (P ^ A * (Q ^ B * R ^ C * S ^ D)) hG0 :=
    hPerfect.cast hFpow
  have hdvdOfMem : ∀ Y : F2Poly, Y ∈ primeSupport F →
      Y ∣ P ^ A * (Q ^ B * R ^ C * S ^ D) := by
    intro Y hY
    have hYdvdF := (prime_data_of_mem_primeSupport hF0 hY).2.2
    rwa [hFpow] at hYdvdF
  have hPs : P ∈ primeSupport F := by rw [hsupport]; simp
  have hQs : Q ∈ primeSupport F := by rw [hsupport]; simp
  have hRs : R ∈ primeSupport F := by rw [hsupport]; simp
  have hSs : S ∈ primeSupport F := by rw [hsupport]; simp
  obtain ⟨a, b, c, d, hA, hB, hC, hD, ha0, hb0, hc0, hd0⟩ :=
    exists_pos_half_exponents_of_four_dvd hPerfectG
      hP hPM hQ hQM hR hRM hS hSM hPQ hPR hPS hQR hQS hRS
      (hdvdOfMem P hPs) (hdvdOfMem Q hQs) (hdvdOfMem R hRs) (hdvdOfMem S hSs)
  rw [hA, hB, hC, hD] at hFpow
  exact ⟨a, b, c, d, hFpow, ha0, hb0, hc0, hd0⟩

/-- 指定三支撑点的正半偶指数表示。 -/
theorem exists_even_three_pow_of_support
    {Q R S : F2Poly}
    (hF0 : F ≠ 0) (hPerfect : OddPerfectPolynomial F hF0)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hR : Irreducible R) (hRM : R.Monic)
    (hS : Irreducible S) (hSM : S.Monic)
    (hQR : Q ≠ R) (hQS : Q ≠ S) (hRS : R ≠ S)
    (hsupport : primeSupport F = {Q, R, S}) :
    ∃ a b c : ℕ,
      F = Q ^ (2 * a) * (R ^ (2 * b) * S ^ (2 * c)) ∧
      0 < a ∧ 0 < b ∧ 0 < c := by
  have hmem : ∀ Y ∈ normalizedFactors F, Y = Q ∨ Y = R ∨ Y = S := by
    intro Y hY
    have hYs : Y ∈ primeSupport F := mem_primeSupport.mpr hY
    rw [hsupport] at hYs
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hYs
  obtain ⟨A, B, C, hFpow⟩ := eq_three_pow_of_support_subset
    hQ hQM hR hRM hS hSM hQR hQS hRS hF0 hPerfect.monic hmem
  have hG0 : Q ^ A * R ^ B * S ^ C ≠ 0 := by
    rw [← hFpow]
    exact hF0
  have hFpow' : F = Q ^ A * (R ^ B * S ^ C) := by
    rw [hFpow]
    ring
  have hG0' : Q ^ A * (R ^ B * S ^ C) ≠ 0 := by
    rw [← hFpow']
    exact hF0
  have hPerfectG : OddPerfectPolynomial (Q ^ A * (R ^ B * S ^ C)) hG0' :=
    hPerfect.cast hFpow'
  have hdvdOfMem : ∀ Y : F2Poly, Y ∈ primeSupport F →
      Y ∣ Q ^ A * (R ^ B * S ^ C) := by
    intro Y hY
    have hYdvdF := (prime_data_of_mem_primeSupport hF0 hY).2.2
    rwa [hFpow'] at hYdvdF
  have hQs : Q ∈ primeSupport F := by rw [hsupport]; simp
  have hRs : R ∈ primeSupport F := by rw [hsupport]; simp
  have hSs : S ∈ primeSupport F := by rw [hsupport]; simp
  have hQdvd := hdvdOfMem Q hQs
  have hRdvd := hdvdOfMem R hRs
  have hSdvd := hdvdOfMem S hSs
  have hQfin : FiniteMultiplicity Q (Q ^ A * (R ^ B * S ^ C)) :=
    FiniteMultiplicity.of_not_isUnit (prime_of_irreducible hQ).not_isUnit hG0'
  have hRfin : FiniteMultiplicity R (Q ^ A * (R ^ B * S ^ C)) :=
    FiniteMultiplicity.of_not_isUnit (prime_of_irreducible hR).not_isUnit hG0'
  have hSfin : FiniteMultiplicity S (Q ^ A * (R ^ B * S ^ C)) :=
    FiniteMultiplicity.of_not_isUnit (prime_of_irreducible hS).not_isUnit hG0'
  have hQpos : 0 < A := by
    have hpos := multiplicity_pos_of_prime_dvd hQ hG0' hQdvd
    rw [show Q ^ A * (R ^ B * S ^ C) = Q ^ A * R ^ B * S ^ C by ring,
      multiplicity_Q_three_pow hQ hQM hR hRM hS hSM hQR hQS hRS A B C] at hpos
    exact hpos
  have hRpos : 0 < B := by
    have hpos := multiplicity_pos_of_prime_dvd hR hG0' hRdvd
    rw [show Q ^ A * (R ^ B * S ^ C) = Q ^ A * R ^ B * S ^ C by ring,
      multiplicity_second_three_pow hQ hQM hR hRM hS hSM hQR hQS hRS A B C] at hpos
    exact hpos
  have hSpos : 0 < C := by
    have hpos := multiplicity_pos_of_prime_dvd hS hG0' hSdvd
    rw [show Q ^ A * (R ^ B * S ^ C) = Q ^ A * R ^ B * S ^ C by ring,
      multiplicity_third_three_pow hQ hQM hR hRM hS hSM hQR hQS hRS A B C] at hpos
    exact hpos
  have hQeven := oddPerfect_multiplicity_even hPerfectG hQ
  have hReven := oddPerfect_multiplicity_even hPerfectG hR
  have hSeven := oddPerfect_multiplicity_even hPerfectG hS
  rw [show Q ^ A * (R ^ B * S ^ C) = Q ^ A * R ^ B * S ^ C by ring,
    multiplicity_Q_three_pow hQ hQM hR hRM hS hSM hQR hQS hRS A B C] at hQeven
  rw [show Q ^ A * (R ^ B * S ^ C) = Q ^ A * R ^ B * S ^ C by ring,
    multiplicity_second_three_pow hQ hQM hR hRM hS hSM hQR hQS hRS A B C] at hReven
  rw [show Q ^ A * (R ^ B * S ^ C) = Q ^ A * R ^ B * S ^ C by ring,
    multiplicity_third_three_pow hQ hQM hR hRM hS hSM hQR hQS hRS A B C] at hSeven
  obtain ⟨a, hA2⟩ := hQeven
  obtain ⟨b, hB2⟩ := hReven
  obtain ⟨c, hC2⟩ := hSeven
  refine ⟨a, b, c, ?_, by omega, by omega, by omega⟩
  rw [hA2, hB2, hC2] at hFpow'
  simpa [Nat.two_mul] using hFpow'

end

end FormalDerivativeSylvester
