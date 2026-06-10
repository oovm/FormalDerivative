import FormalDerivativeSylvester.TwoPrimes

/-!
# 两素因子完全性的局部幂等式

当 `F=P^aQ^b` 完全时，`σ(F)=S(P,a)S(Q,b)`。
比较 `P,Q` 之外的素位可知两个局部和都不能引入新素因子；
又 `P∤S(P,a)`、`Q∤S(Q,b)`，故必有
`S(P,a)=Q^b` 与 `S(Q,b)=P^a`。
-/

namespace FormalDerivativeSylvester

open Polynomial UniqueFactorizationMonoid

noncomputable section

variable {P Q : F2Poly}

/-- 局部和 `S(P,a)` 整除 `S(P,a)S(Q,b)`。 -/
theorem geomSum_dvd_mul (P Q : F2Poly) (a b : ℕ) :
    geomSum P a ∣ geomSum P a * geomSum Q b :=
  dvd_mul_right _ _

/-- 完全性给出 `S(P,a) ∣ F`。 -/
theorem geomSum_dvd_F_of_perfect {a b : ℕ} {hF : P ^ a * Q ^ b ≠ 0}
    (hPerfect : OddPerfectPolynomial (P ^ a * Q ^ b) hF)
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic) (hPQ : P ≠ Q) :
    geomSum P a ∣ P ^ a * Q ^ b := by
  rw [← hPerfect.perfect,
    monicDivisorSum_two_pow hP hPM hQ hQM hPQ a b hF]
  exact geomSum_dvd_mul P Q a b

/-- 出现在 `S(P,a)` 中的不可约因子也必出现在 `F` 中。 -/
theorem prime_of_mem_geomSum_support {a b : ℕ} {hF : P ^ a * Q ^ b ≠ 0}
    (hPerfect : OddPerfectPolynomial (P ^ a * Q ^ b) hF)
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic) (hPQ : P ≠ Q)
    {R : F2Poly} (hRmem : R ∈ normalizedFactors (geomSum P a)) :
    R = P ∨ R = Q := by
  have hR : Irreducible R := irreducible_of_normalized_factor R hRmem
  have hRM : R.Monic := (Polynomial.mem_normalizedFactors_iff
    (geomSum_ne_zero hP a)).mp hRmem |>.2.1
  have hRdvdS : R ∣ geomSum P a := dvd_of_mem_normalizedFactors hRmem
  have hRdvdF : R ∣ P ^ a * Q ^ b :=
    dvd_trans hRdvdS (geomSum_dvd_F_of_perfect hPerfect hP hPM hQ hQM hPQ)
  have hRprime := prime_of_irreducible hR
  rcases hRprime.dvd_or_dvd hRdvdF with hRp | hRq
  · left
    have hRP : R ∣ P := hRprime.dvd_of_dvd_pow hRp
    exact Polynomial.eq_of_monic_of_associated hRM hPM
      ((hR.dvd_irreducible_iff_associated hP).mp hRP)
  · right
    have hRQ : R ∣ Q := hRprime.dvd_of_dvd_pow hRq
    exact Polynomial.eq_of_monic_of_associated hRM hQM
      ((hR.dvd_irreducible_iff_associated hQ).mp hRQ)

/-- `S(P,a)` 的规范因子只能是 `Q`。 -/
theorem normalizedFactors_geomSum_only_Q {a b : ℕ} {hF : P ^ a * Q ^ b ≠ 0}
    (hPerfect : OddPerfectPolynomial (P ^ a * Q ^ b) hF)
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic) (hPQ : P ≠ Q)
    {R : F2Poly} (hRmem : R ∈ normalizedFactors (geomSum P a)) :
    R = Q := by
  rcases prime_of_mem_geomSum_support hPerfect hP hPM hQ hQM hPQ hRmem with hRP | hRQ
  · subst R
    exact (not_dvd_geomSum_self hP a (dvd_of_mem_normalizedFactors hRmem)).elim
  · exact hRQ

/-- **第一局部幂等式。** -/
theorem geomSum_P_eq_Q_pow {a b : ℕ} {hF : P ^ a * Q ^ b ≠ 0}
    (hPerfect : OddPerfectPolynomial (P ^ a * Q ^ b) hF)
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic) (hPQ : P ≠ Q) :
    geomSum P a = Q ^ b := by
  let c := (normalizedFactors (geomSum P a)).card
  have heq := eq_pow_of_normalizedFactors_only hP hPM a c Q
    (fun R hR => normalizedFactors_geomSum_only_Q hPerfect hP hPM hQ hQM hPQ hR) rfl
  have hmult := congrArg (multiplicity Q) heq
  have hQprime := prime_of_irreducible hQ
  rw [multiplicity_pow hQprime] at hmult
  have hQQ : multiplicity Q Q = 1 := by
    simpa using multiplicity_pow_self_of_prime hQprime 1
  rw [hQQ, mul_one] at hmult
  have hc : c = b := by
    have hFmult := congrArg (multiplicity Q) hPerfect.perfect
    rw [monicDivisorSum_two_pow hP hPM hQ hQM hPQ a b hF,
      polynomialMultiplicity_mul Q hQ (geomSum_ne_zero hP a)
        (geomSum_ne_zero hQ b),
      multiplicity_Q_two_pow hP hPM hQ hQM hPQ a b] at hFmult
    have hQmultP : multiplicity Q (geomSum P a) = c := hmult
    have hQmultQ : multiplicity Q (geomSum Q b) = 0 :=
      multiplicity_eq_zero_of_not_dvd (not_dvd_geomSum_self hQ b)
    rw [hQmultP, hQmultQ, add_zero] at hFmult
    exact hFmult
  rw [hc] at heq
  exact heq

end

end FormalDerivativeSylvester
