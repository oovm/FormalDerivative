import FormalDerivativeSylvester.TwoPrimeContradiction

/-!
# 至少三个不同素因子

单因子与两因子情形均已排除。这里把“支撑集至多含两个元素”的候选
重新写成 `P^a` 或 `P^aQ^b`，从而得到第三个不同的首一不可约因子。
-/

namespace FormalDerivativeSylvester

open Polynomial UniqueFactorizationMonoid Multiset

noncomputable section

variable {F : F2Poly}

/-- `F` 的规范因子表只含 `P,Q` 时，`F=P^aQ^b`。 -/
theorem eq_two_pow_of_support_subset {P Q : F2Poly}
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic) (hPQ : P ≠ Q)
    (hF : F ≠ 0) (hFM : F.Monic)
    (hsupport : ∀ R ∈ normalizedFactors F, R = P ∨ R = Q) :
    ∃ a b : ℕ, F = P ^ a * Q ^ b := by
  let a := count P (normalizedFactors F)
  let b := count Q (normalizedFactors F)
  have hrep : normalizedFactors F = replicate a P + replicate b Q := by
    apply Multiset.ext.mpr
    intro R
    by_cases hRP : R = P
    · subst R
      exact (count_P_replicate_two hPQ a b).symm
    · by_cases hRQ : R = Q
      · subst R
        exact (count_Q_replicate_two hPQ a b).symm
      · have hnot : R ∉ normalizedFactors F := by
          intro hmem
          rcases hsupport R hmem with h | h
          · exact hRP h
          · exact hRQ h
        rw [count_eq_zero.mpr hnot]
        have hPR : P ≠ R := fun h => hRP h.symm
        have hQR : Q ≠ R := fun h => hRQ h.symm
        simp [a, b, count_add, count_replicate, hPR, hQR]
  have hlead := leadingCoeff_mul_prod_normalizedFactors F
  rw [hFM.leadingCoeff, C_1, one_mul, hrep, prod_add, prod_replicate,
    prod_replicate] at hlead
  exact ⟨a, b, hlead.symm⟩

/-- **至少三个不同素因子。** -/
theorem oddPerfect_exists_three_distinct_primes {hF : F ≠ 0}
    (hPerfect : OddPerfectPolynomial F hF) :
    ∃ P Q R : F2Poly,
      Irreducible P ∧ P.Monic ∧ P ∣ F ∧
      Irreducible Q ∧ Q.Monic ∧ Q ∣ F ∧ P ≠ Q ∧
      Irreducible R ∧ R.Monic ∧ R ∣ F ∧ R ≠ P ∧ R ≠ Q := by
  obtain ⟨P, Q, hP, hPM, hPdvd, hQ, hQM, hQdvd, hPQ⟩ :=
    oddPerfect_exists_two_distinct_primes hPerfect
  have hPmem := (Polynomial.mem_normalizedFactors_iff hF).mpr ⟨hP, hPM, hPdvd⟩
  have hQmem := (Polynomial.mem_normalizedFactors_iff hF).mpr ⟨hQ, hQM, hQdvd⟩
  by_contra hno
  have hsupport : ∀ R ∈ normalizedFactors F, R = P ∨ R = Q := by
    intro R hR
    have hRspec := (Polynomial.mem_normalizedFactors_iff hF).mp hR
    by_contra hnot
    push_neg at hnot
    exact hno ⟨P, Q, R, hP, hPM, hPdvd, hQ, hQM, hQdvd, hPQ,
      hRspec.1, hRspec.2.1, hRspec.2.2, hnot.1, hnot.2⟩
  obtain ⟨a, b, hFpq⟩ :=
    eq_two_pow_of_support_subset hP hPM hQ hQM hPQ hF hPerfect.monic hsupport
  have ha : 0 < a := by
    by_contra ha0
    have ha0' : a = 0 := by omega
    have hPdivQ : P ∣ Q ^ b := by
      rw [hFpq, ha0', pow_zero, one_mul] at hPdvd
      exact hPdvd
    have hPQdvd : P ∣ Q := (prime_of_irreducible hP).dvd_of_dvd_pow hPdivQ
    exact hPQ (Polynomial.eq_of_monic_of_associated hPM hQM
      ((hP.dvd_irreducible_iff_associated hQ).mp hPQdvd))
  have hb : 0 < b := by
    by_contra hb0
    have hb0' : b = 0 := by omega
    have hQdivP : Q ∣ P ^ a := by
      rw [hFpq, hb0', pow_zero, mul_one] at hQdvd
      exact hQdvd
    have hQPdvd : Q ∣ P := (prime_of_irreducible hQ).dvd_of_dvd_pow hQdivP
    have hQP : Q = P := Polynomial.eq_of_monic_of_associated hQM hPM
      ((hQ.dvd_irreducible_iff_associated hP).mp hQPdvd)
    exact hPQ hQP.symm
  subst F
  have hF0 : P ^ a * Q ^ b ≠ 0 := hF
  exact no_oddPerfect_two_pow (hF := hF0) hPerfect hP hPM hQ hQM hPQ ha

end

end FormalDerivativeSylvester
