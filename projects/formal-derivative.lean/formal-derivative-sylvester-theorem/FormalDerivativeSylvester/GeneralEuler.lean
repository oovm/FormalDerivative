import FormalDerivativeSylvester.PrimePowerSum
import FormalDerivativeSylvester.CoprimeSum
import FormalDerivativeSylvester.ThreePrimeSum

/-!
# 一般互素余因子的局部欧拉因子

把 `F = P^a * R` 中的 `P^a` 与其余因子 `R` 分开。若二者互素，则
`σ(F) = S(P,a) * σ(R)`；奇完全性因而给出 `S(P,a) ∣ F`。
`S(P,a)` 的每个规范不可约因子都不等于 `P`，并且必须整除 `R`。

本文件还把规范支撑至多含三个首一不可约因子的多项式写成三个素幂的乘积。
-/

namespace FormalDerivativeSylvester

open Polynomial UniqueFactorizationMonoid Multiset

noncomputable section

section PrimePowMul

variable {P Q R : F2Poly}

/-- 素数幂与互素余因子的首一因子和具有局部乘法公式。 -/
theorem monicDivisorSum_primePow_mul (hP : Irreducible P) (hPM : P.Monic)
    (a : ℕ) (hR0 : R ≠ 0) (hPR : IsCoprime P R)
    {hF : P ^ a * R ≠ 0} :
    monicDivisorSum (P ^ a * R) hF =
      geomSum P a * monicDivisorSum R hR0 := by
  have hPa0 : P ^ a ≠ 0 := pow_ne_zero a hP.ne_zero
  have hPaR : IsCoprime (P ^ a) R := hPR.pow_left
  rw [monicDivisorSum_mul_of_isCoprime hPa0 hR0 hPaR,
    monicDivisorSum_primePow hP hPM a hPa0]

/-- 奇完全性把局部等比和变成 `P^a*R` 的因子。 -/
theorem geomSum_primePow_dvd_of_oddPerfect_mul (a : ℕ)
    {hF : P ^ a * R ≠ 0}
    (hPerfect : OddPerfectPolynomial (P ^ a * R) hF)
    (hP : Irreducible P) (hPM : P.Monic)
    (hR0 : R ≠ 0) (hPR : IsCoprime P R) :
    geomSum P a ∣ P ^ a * R := by
  rw [← hPerfect.perfect,
    monicDivisorSum_primePow_mul hP hPM a hR0 hPR]
  exact dvd_mul_right _ _

/-- `P` 不出现在它自身的局部等比和的规范因子表中。 -/
theorem ne_P_of_mem_normalizedFactors_geomSum (hP : Irreducible P)
    (a : ℕ) {Q : F2Poly} (hQmem : Q ∈ normalizedFactors (geomSum P a)) :
    Q ≠ P := by
  intro hQP
  subst Q
  exact not_dvd_geomSum_self hP a (dvd_of_mem_normalizedFactors hQmem)

/-- 在完全且互素的背景下，`S(P,a)` 的规范因子必整除余因子 `R`。 -/
theorem dvd_R_of_mem_normalizedFactors_geomSum (a : ℕ)
    {hF : P ^ a * R ≠ 0}
    (hPerfect : OddPerfectPolynomial (P ^ a * R) hF)
    (hP : Irreducible P) (hPM : P.Monic)
    (hR0 : R ≠ 0) (hPR : IsCoprime P R)
    {Q : F2Poly} (hQmem : Q ∈ normalizedFactors (geomSum P a)) :
    Q ∣ R := by
  have hQirr : Irreducible Q := irreducible_of_normalized_factor Q hQmem
  have hQmon : Q.Monic :=
    (Polynomial.mem_normalizedFactors_iff (geomSum_ne_zero hP a)).mp hQmem |>.2.1
  have hQdvdS : Q ∣ geomSum P a := dvd_of_mem_normalizedFactors hQmem
  have hQdvdF : Q ∣ P ^ a * R :=
    dvd_trans hQdvdS (geomSum_primePow_dvd_of_oddPerfect_mul
      a hPerfect hP hPM hR0 hPR)
  have hQprime := prime_of_irreducible hQirr
  rcases hQprime.dvd_or_dvd hQdvdF with hQPa | hQR
  · have hQP : Q ∣ P := hQprime.dvd_of_dvd_pow hQPa
    have hQeqP : Q = P := Polynomial.eq_of_monic_of_associated hQmon hPM
      ((hQirr.dvd_irreducible_iff_associated hP).mp hQP)
    exact (ne_P_of_mem_normalizedFactors_geomSum hP a hQmem hQeqP).elim
  · exact hQR

/-- 局部等比和的规范因子既不是 `P`，又整除互素余因子。 -/
theorem ne_P_and_dvd_R_of_mem_normalizedFactors_geomSum (a : ℕ)
    {hF : P ^ a * R ≠ 0}
    (hPerfect : OddPerfectPolynomial (P ^ a * R) hF)
    (hP : Irreducible P) (hPM : P.Monic)
    (hR0 : R ≠ 0) (hPR : IsCoprime P R)
    {Q : F2Poly} (hQmem : Q ∈ normalizedFactors (geomSum P a)) :
    Q ≠ P ∧ Q ∣ R :=
  ⟨ne_P_of_mem_normalizedFactors_geomSum hP a hQmem,
    dvd_R_of_mem_normalizedFactors_geomSum
      a hPerfect hP hPM hR0 hPR hQmem⟩

/-- 上述规范因子实际上属于 `R` 的规范支撑。 -/
theorem mem_normalizedFactors_R_of_mem_normalizedFactors_geomSum (a : ℕ)
    {hF : P ^ a * R ≠ 0}
    (hPerfect : OddPerfectPolynomial (P ^ a * R) hF)
    (hP : Irreducible P) (hPM : P.Monic)
    (hR0 : R ≠ 0) (hPR : IsCoprime P R)
    {Q : F2Poly} (hQmem : Q ∈ normalizedFactors (geomSum P a)) :
    Q ∈ normalizedFactors R := by
  have hQirr : Irreducible Q := irreducible_of_normalized_factor Q hQmem
  have hQmon : Q.Monic :=
    (Polynomial.mem_normalizedFactors_iff (geomSum_ne_zero hP a)).mp hQmem |>.2.1
  exact (Polynomial.mem_normalizedFactors_iff hR0).mpr
    ⟨hQirr, hQmon, dvd_R_of_mem_normalizedFactors_geomSum
      a hPerfect hP hPM hR0 hPR hQmem⟩

end PrimePowMul

section ThreeSupport

variable {Q R S G : F2Poly}

/-- 规范支撑只含三个互异首一不可约因子时，多项式是这三个素幂的乘积。 -/
theorem eq_three_pow_of_support_subset
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hR : Irreducible R) (hRM : R.Monic)
    (hS : Irreducible S) (hSM : S.Monic)
    (hQR : Q ≠ R) (hQS : Q ≠ S) (hRS : R ≠ S)
    (hG0 : G ≠ 0) (hGM : G.Monic)
    (hsupport : ∀ X ∈ normalizedFactors G, X = Q ∨ X = R ∨ X = S) :
    ∃ u v w : ℕ, G = Q ^ u * R ^ v * S ^ w := by
  let u := count Q (normalizedFactors G)
  let v := count R (normalizedFactors G)
  let w := count S (normalizedFactors G)
  have hrep : normalizedFactors G = replicate u Q + replicate v R + replicate w S := by
    apply Multiset.ext.mpr
    intro X
    by_cases hXQ : X = Q
    · subst X
      have hRQ : R ≠ Q := fun h => hQR h.symm
      have hSQ : S ≠ Q := fun h => hQS h.symm
      simp [u, v, w, count_add, count_replicate_self, count_replicate, hRQ, hSQ]
    · by_cases hXR : X = R
      · subst X
        have hRQ : Q ≠ R := hQR
        have hSR : S ≠ R := fun h => hRS h.symm
        simp [u, v, w, count_add, count_replicate_self, count_replicate, hRQ, hSR]
      · by_cases hXS : X = S
        · subst X
          have hSQ : Q ≠ S := hQS
          have hSR : R ≠ S := hRS
          simp [u, v, w, count_add, count_replicate_self, count_replicate, hSQ, hSR]
        · have hnot : X ∉ normalizedFactors G := by
            intro hmem
            rcases hsupport X hmem with hX | hX | hX
            · exact hXQ hX
            · exact hXR hX
            · exact hXS hX
          rw [count_eq_zero.mpr hnot]
          have hQX : Q ≠ X := fun h => hXQ h.symm
          have hRX : R ≠ X := fun h => hXR h.symm
          have hSX : S ≠ X := fun h => hXS h.symm
          simp [u, v, w, count_add, count_replicate, hQX, hRX, hSX]
  have hlead := leadingCoeff_mul_prod_normalizedFactors G
  rw [hGM.leadingCoeff, C_1, one_mul, hrep, prod_add, prod_add,
    prod_replicate, prod_replicate, prod_replicate] at hlead
  exact ⟨u, v, w, hlead.symm⟩

/-- 规范支撑只含四个互异首一不可约因子时，多项式是这四个素幂的乘积。 -/
theorem eq_four_pow_of_support_subset
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hR : Irreducible R) (hRM : R.Monic)
    (hS : Irreducible S) (hSM : S.Monic)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hPS : P ≠ S)
    (hQR : Q ≠ R) (hQS : Q ≠ S) (hRS : R ≠ S)
    (hF0 : G ≠ 0) (hGM : G.Monic)
    (hsupport : ∀ X ∈ normalizedFactors G, X = P ∨ X = Q ∨ X = R ∨ X = S) :
    ∃ a b c d : ℕ, G = P ^ a * (Q ^ b * R ^ c * S ^ d) := by
  let a := count P (normalizedFactors G)
  let b := count Q (normalizedFactors G)
  let c := count R (normalizedFactors G)
  let d := count S (normalizedFactors G)
  have hrep : normalizedFactors G =
      replicate a P + replicate b Q + replicate c R + replicate d S := by
    apply Multiset.ext.mpr
    intro X
    by_cases hXP : X = P
    · subst X
      have hQP : Q ≠ P := fun h => hPQ h.symm
      have hRP : R ≠ P := fun h => hPR h.symm
      have hSP : S ≠ P := fun h => hPS h.symm
      simp [a, b, c, d, count_add, count_replicate, hQP, hRP, hSP]
    · by_cases hXQ : X = Q
      · subst X
        have hPQ' : P ≠ Q := hPQ
        have hRQ : R ≠ Q := fun h => hQR h.symm
        have hSQ : S ≠ Q := fun h => hQS h.symm
        simp [a, b, c, d, count_add, count_replicate, hPQ', hRQ, hSQ]
      · by_cases hXR : X = R
        · subst X
          have hPR' : P ≠ R := hPR
          have hQR' : Q ≠ R := hQR
          have hSR : S ≠ R := fun h => hRS h.symm
          simp [a, b, c, d, count_add, count_replicate, hPR', hQR', hSR]
        · by_cases hXS : X = S
          · subst X
            simp [a, b, c, d, count_add, count_replicate, hPS, hQS, hRS]
          · have hnot : X ∉ normalizedFactors G := by
              intro hmem
              rcases hsupport X hmem with h | h | h | h
              · exact hXP h
              · exact hXQ h
              · exact hXR h
              · exact hXS h
            have hPX : P ≠ X := fun h => hXP h.symm
            have hQX : Q ≠ X := fun h => hXQ h.symm
            have hRX : R ≠ X := fun h => hXR h.symm
            have hSX : S ≠ X := fun h => hXS h.symm
            rw [count_eq_zero.mpr hnot]
            simp [a, b, c, d, count_add, count_replicate, hPX, hQX, hRX, hSX]
  have hlead := leadingCoeff_mul_prod_normalizedFactors G
  rw [hGM.leadingCoeff, C_1, one_mul, hrep, prod_add, prod_add, prod_add,
    prod_replicate, prod_replicate, prod_replicate, prod_replicate] at hlead
  refine ⟨a, b, c, d, ?_⟩
  have hpow : P ^ a * Q ^ b * R ^ c * S ^ d =
      P ^ a * (Q ^ b * R ^ c * S ^ d) := by ring
  exact hlead.symm.trans hpow

/-- 四素幂完全式中，`S(P,a)` 只能由其余三个素位的幂组成。 -/
theorem exists_geomSum_eq_three_pow_of_oddPerfect_four_pow
    {P Q R S : F2Poly} (a b c d : ℕ)
    {hF : P ^ a * (Q ^ b * R ^ c * S ^ d) ≠ 0}
    (hPerfect : OddPerfectPolynomial (P ^ a * (Q ^ b * R ^ c * S ^ d)) hF)
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hR : Irreducible R) (hRM : R.Monic)
    (hS : Irreducible S) (hSM : S.Monic)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hPS : P ≠ S)
    (hQR : Q ≠ R) (hQS : Q ≠ S) (hRS : R ≠ S) :
    ∃ u v w : ℕ, geomSum P a = Q ^ u * R ^ v * S ^ w := by
  let T := Q ^ b * R ^ c * S ^ d
  have hT0 : T ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero b hQ.ne_zero)
      (pow_ne_zero c hR.ne_zero)) (pow_ne_zero d hS.ne_zero)
  have hPnotQ : ¬P ∣ Q := by
    intro hPdvd
    exact hPQ (Polynomial.eq_of_monic_of_associated hPM hQM
      ((hP.dvd_irreducible_iff_associated hQ).mp hPdvd))
  have hPnotR : ¬P ∣ R := by
    intro hPdvd
    exact hPR (Polynomial.eq_of_monic_of_associated hPM hRM
      ((hP.dvd_irreducible_iff_associated hR).mp hPdvd))
  have hPnotS : ¬P ∣ S := by
    intro hPdvd
    exact hPS (Polynomial.eq_of_monic_of_associated hPM hSM
      ((hP.dvd_irreducible_iff_associated hS).mp hPdvd))
  have hPprime := prime_of_irreducible hP
  have hPnotT : ¬P ∣ T := by
    intro hPdvd
    rcases hPprime.dvd_or_dvd hPdvd with hQRC | hSd
    · rcases hPprime.dvd_or_dvd hQRC with hQb | hRc
      · exact hPnotQ (hPprime.dvd_of_dvd_pow hQb)
      · exact hPnotR (hPprime.dvd_of_dvd_pow hRc)
    · exact hPnotS (hPprime.dvd_of_dvd_pow hSd)
  have hPT : IsCoprime P T := hPprime.coprime_iff_not_dvd.mpr hPnotT
  have hsupport : ∀ X ∈ normalizedFactors (geomSum P a),
      X = Q ∨ X = R ∨ X = S := by
    intro X hXmem
    have hXT : X ∈ normalizedFactors T := by
      exact mem_normalizedFactors_R_of_mem_normalizedFactors_geomSum
        a hPerfect hP hPM hT0 hPT hXmem
    rw [show T = Q ^ b * R ^ c * S ^ d from rfl,
      normalizedFactors_three_pow hQ hQM hR hRM hS hSM b c d] at hXT
    simp only [mem_add, mem_replicate] at hXT
    rcases hXT with (hXQ | hXR) | hXS
    · exact Or.inl hXQ.2
    · exact Or.inr (Or.inl hXR.2)
    · exact Or.inr (Or.inr hXS.2)
  exact eq_three_pow_of_support_subset hQ hQM hR hRM hS hSM
    hQR hQS hRS (geomSum_ne_zero hP a) (geomSum_monic hP hPM a) hsupport

end ThreeSupport

end

end FormalDerivativeSylvester
