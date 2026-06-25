import FormalDerivativeSylvester.GeneralEuler

/-!
# 完全性的素位指数守恒

若 `F = σ(F)` 且 `σ(F) = ∏ S(P_i,a_i)`，则对每个基素位 `X`，
`∑_i multiplicity X (S(P_i,a_i)) = multiplicity X F`。
在四素因子情形，基素数 `P` 不整除 `S(P,a)`，而其余三个局部和的
`P` -重数分别记为 `a₂,a₃,a₄`；右边恰为 `P` 的原指数 `a`。
-/

namespace FormalDerivativeSylvester

open Polynomial UniqueFactorizationMonoid

noncomputable section

variable {P Q R S : F2Poly}

/-- 三个素幂乘积中 `P` 的重数，假定 `P` 与 `Q,R,S` 互异。 -/
theorem multiplicity_P_three_pow
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hR : Irreducible R) (hRM : R.Monic)
    (hS : Irreducible S) (hSM : S.Monic)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hPS : P ≠ S)
    (u v w : ℕ) :
    multiplicity P (Q ^ u * R ^ v * S ^ w) = 0 := by
  have hPprime := prime_of_irreducible hP
  have hPnotQ : ¬P ∣ Q := by
    intro h
    exact hPQ (eq_of_monic_of_associated hPM hQM
      ((hP.dvd_irreducible_iff_associated hQ).mp h))
  have hPnotR : ¬P ∣ R := by
    intro h
    exact hPR (eq_of_monic_of_associated hPM hRM
      ((hP.dvd_irreducible_iff_associated hR).mp h))
  have hPnotS : ¬P ∣ S := by
    intro h
    exact hPS (eq_of_monic_of_associated hPM hSM
      ((hP.dvd_irreducible_iff_associated hS).mp h))
  have hPnotQu : ¬P ∣ Q ^ u := fun h => hPnotQ (hPprime.dvd_of_dvd_pow h)
  have hPnotRv : ¬P ∣ R ^ v := fun h => hPnotR (hPprime.dvd_of_dvd_pow h)
  have hPnotSw : ¬P ∣ S ^ w := fun h => hPnotS (hPprime.dvd_of_dvd_pow h)
  have hPnotQRS : ¬P ∣ Q ^ u * R ^ v * S ^ w := by
    intro h
    rcases hPprime.dvd_or_dvd h with hQR | hS
    · rcases hPprime.dvd_or_dvd hQR with hQ | hR
      · exact hPnotQu hQ
      · exact hPnotRv hR
    · exact hPnotSw hS
  exact multiplicity_eq_zero_of_not_dvd hPnotQRS

/-- 四素幂候选中 `P` 的重数就是 `a`。 -/
theorem multiplicity_P_four_pow
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hR : Irreducible R) (hRM : R.Monic)
    (hS : Irreducible S) (hSM : S.Monic)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hPS : P ≠ S)
    (a b c d : ℕ) :
    multiplicity P (P ^ a * Q ^ b * R ^ c * S ^ d) = a := by
  have hPa0 : P ^ a ≠ 0 := pow_ne_zero a hP.ne_zero
  have hQRS0 : Q ^ b * R ^ c * S ^ d ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero b hQ.ne_zero) (pow_ne_zero c hR.ne_zero))
      (pow_ne_zero d hS.ne_zero)
  rw [show P ^ a * Q ^ b * R ^ c * S ^ d = P ^ a * (Q ^ b * R ^ c * S ^ d) by ring,
    polynomialMultiplicity_mul P hP hPa0 hQRS0,
    multiplicity_pow_self_of_prime (prime_of_irreducible hP),
    multiplicity_P_three_pow hP hPM hQ hQM hR hRM hS hSM hPQ hPR hPS b c d,
    add_zero]

/-- 三个互异素幂中，基素数 `Q` 的重数恰为其指数 `u`。 -/
theorem multiplicity_Q_three_pow
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hR : Irreducible R) (hRM : R.Monic)
    (hS : Irreducible S) (hSM : S.Monic)
    (hQR : Q ≠ R) (hQS : Q ≠ S) (hRS : R ≠ S)
    (u v w : ℕ) :
    multiplicity Q (Q ^ u * R ^ v * S ^ w) = u := by
  have hQu0 : Q ^ u ≠ 0 := pow_ne_zero u hQ.ne_zero
  have hRv0 : R ^ v ≠ 0 := pow_ne_zero v hR.ne_zero
  have hSw0 : S ^ w ≠ 0 := pow_ne_zero w hS.ne_zero
  have hRS0 : R ^ v * S ^ w ≠ 0 := mul_ne_zero hRv0 hSw0
  have hQnotR : ¬Q ∣ R := by
    intro h
    exact hQR (eq_of_monic_of_associated hQM hRM
      ((hQ.dvd_irreducible_iff_associated hR).mp h))
  have hQnotS : ¬Q ∣ S := by
    intro h
    exact hQS (eq_of_monic_of_associated hQM hSM
      ((hQ.dvd_irreducible_iff_associated hS).mp h))
  have hQnotRv : ¬Q ∣ R ^ v := fun h =>
    hQnotR ((prime_of_irreducible hQ).dvd_of_dvd_pow h)
  have hQnotSw : ¬Q ∣ S ^ w := fun h =>
    hQnotS ((prime_of_irreducible hQ).dvd_of_dvd_pow h)
  have hQnotRS : ¬Q ∣ R ^ v * S ^ w := by
    intro h
    rcases (prime_of_irreducible hQ).dvd_or_dvd h with hR | hS
    · exact hQnotRv hR
    · exact hQnotSw hS
  have hEq : Q ^ u * R ^ v * S ^ w = Q ^ u * (R ^ v * S ^ w) := by ring
  rw [hEq, polynomialMultiplicity_mul Q hQ hQu0 hRS0,
    multiplicity_pow_self_of_prime (prime_of_irreducible hQ),
    multiplicity_eq_zero_of_not_dvd hQnotRS, add_zero]

/-- 第二个素位在 `X^u * Y^v * Z^w` 中的重数为 `v`。 -/
theorem multiplicity_second_three_pow
    {X Y Z : F2Poly}
    (hX : Irreducible X) (hXM : X.Monic)
    (hY : Irreducible Y) (hYM : Y.Monic)
    (hZ : Irreducible Z) (hZM : Z.Monic)
    (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z)
    (u v w : ℕ) :
    multiplicity Y (X ^ u * Y ^ v * Z ^ w) = v := by
  have hEq : X ^ u * Y ^ v * Z ^ w = Y ^ v * X ^ u * Z ^ w := by ring
  rw [hEq]
  exact multiplicity_Q_three_pow hY hYM hX hXM hZ hZM
    (fun h => hXY h.symm) hYZ hXZ v u w

/-- 第三个素位在 `X^u * Y^v * Z^w` 中的重数为 `w`。 -/
theorem multiplicity_third_three_pow
    {X Y Z : F2Poly}
    (hX : Irreducible X) (hXM : X.Monic)
    (hY : Irreducible Y) (hYM : Y.Monic)
    (hZ : Irreducible Z) (hZM : Z.Monic)
    (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z)
    (u v w : ℕ) :
    multiplicity Z (X ^ u * Y ^ v * Z ^ w) = w := by
  have hEq : X ^ u * Y ^ v * Z ^ w = Z ^ w * X ^ u * Y ^ v := by ring
  rw [hEq]
  exact multiplicity_Q_three_pow hZ hZM hX hXM hY hYM
    (fun h => hXZ h.symm) (fun h => hYZ h.symm) hXY w u v

/-- 若局部和等于 `Q^u R^v S^w`，则 `Q` 的重数就是 `u`。 -/
theorem multiplicity_Q_of_geomSum_eq_three_pow
    {P Q R S : F2Poly} {a u v w : ℕ}
    (hP : Irreducible P) (hQ : Irreducible Q) (hQM : Q.Monic)
    (hR : Irreducible R) (hRM : R.Monic)
    (hS : Irreducible S) (hSM : S.Monic)
    (hQR : Q ≠ R) (hQS : Q ≠ S) (hRS : R ≠ S)
    (hEq : geomSum P a = Q ^ u * R ^ v * S ^ w) :
    multiplicity Q (geomSum P a) = u := by
  rw [hEq]
  exact multiplicity_Q_three_pow hQ hQM hR hRM hS hSM hQR hQS hRS u v w

/-- 完全性结构可沿候选多项式的等式传输。 -/
theorem OddPerfectPolynomial.cast {F G : F2Poly} {hF : F ≠ 0} {hG : G ≠ 0}
    (hFG : F = G) (hPerfect : OddPerfectPolynomial F hF) :
    OddPerfectPolynomial G hG := by
  subst G
  exact hPerfect

/-- 由 `P∣F` 得 `multiplicity P F > 0`。 -/
theorem multiplicity_pos_of_prime_dvd {P F : F2Poly} (hP : Irreducible P)
    (hF0 : F ≠ 0) (hPdvd : P ∣ F) : 0 < multiplicity P F := by
  exact multiplicity_pos_of_dvd hPdvd
    (FiniteMultiplicity.of_not_isUnit (prime_of_irreducible hP).not_isUnit hF0)

/-- 因子和只依赖多项式本身，非零证明与乘积结合方式不影响结果。 -/
theorem monicDivisorSum_congr_poly {A B : F2Poly} (hA0 : A ≠ 0) (hB0 : B ≠ 0)
    (hAB : A = B) : monicDivisorSum A hA0 = monicDivisorSum B hB0 := by
  subst B
  rfl

/-- 完全性在 `P` 素位给出的指数守恒：`a = v_P(S(Q,b))+v_P(S(R,c))+v_P(S(S,d))`。 -/
theorem exponent_conservation_P_of_oddPerfect_four_pow
    (a b c d : ℕ)
    {hF : P ^ a * (Q ^ b * R ^ c * S ^ d) ≠ 0}
    (hPerfect : OddPerfectPolynomial (P ^ a * (Q ^ b * R ^ c * S ^ d)) hF)
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hR : Irreducible R) (hRM : R.Monic)
    (hS : Irreducible S) (hSM : S.Monic)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hPS : P ≠ S)
    (hQR : Q ≠ R) (hQS : Q ≠ S) (hRS : R ≠ S) :
    a = multiplicity P (geomSum Q b) +
      multiplicity P (geomSum R c) + multiplicity P (geomSum S d) := by
  have hPa0 : P ^ a ≠ 0 := pow_ne_zero a hP.ne_zero
  have hQb0 : Q ^ b ≠ 0 := pow_ne_zero b hQ.ne_zero
  have hRc0 : R ^ c ≠ 0 := pow_ne_zero c hR.ne_zero
  have hSd0 : S ^ d ≠ 0 := pow_ne_zero d hS.ne_zero
  have hQR0 : Q ^ b * R ^ c ≠ 0 := mul_ne_zero hQb0 hRc0
  have hQRS0 : Q ^ b * R ^ c * S ^ d ≠ 0 := mul_ne_zero hQR0 hSd0
  have hPRcop : IsCoprime P (Q ^ b * R ^ c * S ^ d) := by
    apply (prime_of_irreducible hP).coprime_iff_not_dvd.mpr
    intro hdvd
    rcases (prime_of_irreducible hP).dvd_or_dvd hdvd with hQR | hSpow
    · rcases (prime_of_irreducible hP).dvd_or_dvd hQR with hQpow | hRpow
      · exact hPQ (eq_of_monic_of_associated hPM hQM
          ((hP.dvd_irreducible_iff_associated hQ).mp
            ((prime_of_irreducible hP).dvd_of_dvd_pow hQpow)))
      · exact hPR (eq_of_monic_of_associated hPM hRM
          ((hP.dvd_irreducible_iff_associated hR).mp
            ((prime_of_irreducible hP).dvd_of_dvd_pow hRpow)))
    · exact hPS (eq_of_monic_of_associated hPM hSM
        ((hP.dvd_irreducible_iff_associated hS).mp
          ((prime_of_irreducible hP).dvd_of_dvd_pow hSpow)))
  have hQRS0' : Q ^ b * (R ^ c * S ^ d) ≠ 0 :=
    mul_ne_zero hQb0 (mul_ne_zero hRc0 hSd0)
  have hQsum : monicDivisorSum (Q ^ b * (R ^ c * S ^ d)) hQRS0' =
      geomSum Q b * (geomSum R c * geomSum S d) := by
    have hQMcop : IsCoprime Q (R ^ c * S ^ d) := by
      apply (prime_of_irreducible hQ).coprime_iff_not_dvd.mpr
      intro hdvd
      rcases (prime_of_irreducible hQ).dvd_or_dvd hdvd with hRpow | hSpow
      · exact hQR (eq_of_monic_of_associated hQM hRM
          ((hQ.dvd_irreducible_iff_associated hR).mp
            ((prime_of_irreducible hQ).dvd_of_dvd_pow hRpow)))
      · exact hQS (eq_of_monic_of_associated hQM hSM
          ((hQ.dvd_irreducible_iff_associated hS).mp
            ((prime_of_irreducible hQ).dvd_of_dvd_pow hSpow)))
    have hRScop : IsCoprime R (S ^ d) := by
      apply (prime_of_irreducible hR).coprime_iff_not_dvd.mpr
      intro hdvd
      exact hRS (eq_of_monic_of_associated hRM hSM
        ((hR.dvd_irreducible_iff_associated hS).mp
          ((prime_of_irreducible hR).dvd_of_dvd_pow hdvd)))
    rw [monicDivisorSum_mul_of_isCoprime hQb0 (mul_ne_zero hRc0 hSd0) hQMcop.pow_left,
      monicDivisorSum_primePow hQ hQM b hQb0,
      monicDivisorSum_mul_of_isCoprime hRc0 hSd0 hRScop.pow_left,
      monicDivisorSum_primePow hR hRM c hRc0,
      monicDivisorSum_primePow hS hSM d hSd0]
  have hQRS_eq : Q ^ b * R ^ c * S ^ d = Q ^ b * (R ^ c * S ^ d) := by ring
  have hQsum_left : monicDivisorSum (Q ^ b * R ^ c * S ^ d) hQRS0 =
      monicDivisorSum (Q ^ b * (R ^ c * S ^ d)) hQRS0' :=
    monicDivisorSum_congr_poly hQRS0 hQRS0' hQRS_eq
  have hsum : monicDivisorSum (P ^ a * (Q ^ b * R ^ c * S ^ d)) hF =
      geomSum P a * (geomSum Q b * geomSum R c * geomSum S d) := by
    rw [monicDivisorSum_primePow_mul hP hPM a hQRS0 hPRcop, hQsum_left, hQsum]
    ring
  have hperfect' : geomSum P a * (geomSum Q b * geomSum R c * geomSum S d) =
      P ^ a * (Q ^ b * R ^ c * S ^ d) := by
    rw [← hsum]
    exact hPerfect.perfect
  have hGPa0 : geomSum P a ≠ 0 := geomSum_ne_zero hP a
  have hGQb0 : geomSum Q b ≠ 0 := geomSum_ne_zero hQ b
  have hGRc0 : geomSum R c ≠ 0 := geomSum_ne_zero hR c
  have hGSd0 : geomSum S d ≠ 0 := geomSum_ne_zero hS d
  have hGQRS0 : geomSum Q b * geomSum R c * geomSum S d ≠ 0 :=
    mul_ne_zero (mul_ne_zero hGQb0 hGRc0) hGSd0
  have hmult := congrArg (multiplicity P) hperfect'
  rw [polynomialMultiplicity_mul P hP hGPa0 hGQRS0,
    polynomialMultiplicity_mul P hP (mul_ne_zero hGQb0 hGRc0) hGSd0,
    polynomialMultiplicity_mul P hP hGQb0 hGRc0,
    polynomialMultiplicity_mul P hP hPa0 hQRS0,
    multiplicity_pow_self_of_prime (prime_of_irreducible hP),
    multiplicity_P_three_pow hP hPM hQ hQM hR hRM hS hSM hPQ hPR hPS b c d,
    add_zero, multiplicity_eq_zero_of_not_dvd (not_dvd_geomSum_self hP a), zero_add] at hmult
  exact hmult.symm

/-- `Q` 素位的指数守恒。 -/
theorem exponent_conservation_Q_of_oddPerfect_four_pow
    (a b c d : ℕ) {hF : P ^ a * (Q ^ b * R ^ c * S ^ d) ≠ 0}
    (hPerfect : OddPerfectPolynomial (P ^ a * (Q ^ b * R ^ c * S ^ d)) hF)
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hR : Irreducible R) (hRM : R.Monic)
    (hS : Irreducible S) (hSM : S.Monic)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hPS : P ≠ S)
    (hQR : Q ≠ R) (hQS : Q ≠ S) (hRS : R ≠ S) :
    b = multiplicity Q (geomSum P a) +
      multiplicity Q (geomSum R c) + multiplicity Q (geomSum S d) := by
  let G := Q ^ b * (P ^ a * R ^ c * S ^ d)
  have hFG : P ^ a * (Q ^ b * R ^ c * S ^ d) = G := by ring
  have hG0 : G ≠ 0 := fun hz => hF (hFG.trans hz)
  have hPG : OddPerfectPolynomial G hG0 := hPerfect.cast hFG
  exact exponent_conservation_P_of_oddPerfect_four_pow b a c d hPG
    hQ hQM hP hPM hR hRM hS hSM
    (fun h => hPQ h.symm) hQR hQS hPR hPS hRS

/-- `R` 素位的指数守恒。 -/
theorem exponent_conservation_R_of_oddPerfect_four_pow
    (a b c d : ℕ) {hF : P ^ a * (Q ^ b * R ^ c * S ^ d) ≠ 0}
    (hPerfect : OddPerfectPolynomial (P ^ a * (Q ^ b * R ^ c * S ^ d)) hF)
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hR : Irreducible R) (hRM : R.Monic)
    (hS : Irreducible S) (hSM : S.Monic)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hPS : P ≠ S)
    (hQR : Q ≠ R) (hQS : Q ≠ S) (hRS : R ≠ S) :
    c = multiplicity R (geomSum P a) +
      multiplicity R (geomSum Q b) + multiplicity R (geomSum S d) := by
  let G := R ^ c * (P ^ a * Q ^ b * S ^ d)
  have hFG : P ^ a * (Q ^ b * R ^ c * S ^ d) = G := by ring
  have hG0 : G ≠ 0 := fun hz => hF (hFG.trans hz)
  have hPG : OddPerfectPolynomial G hG0 := hPerfect.cast hFG
  exact exponent_conservation_P_of_oddPerfect_four_pow c a b d hPG
    hR hRM hP hPM hQ hQM hS hSM
    (fun h => hPR h.symm) (fun h => hQR h.symm) hRS hPQ hPS hQS

/-- `S` 素位的指数守恒。 -/
theorem exponent_conservation_S_of_oddPerfect_four_pow
    (a b c d : ℕ) {hF : P ^ a * (Q ^ b * R ^ c * S ^ d) ≠ 0}
    (hPerfect : OddPerfectPolynomial (P ^ a * (Q ^ b * R ^ c * S ^ d)) hF)
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hR : Irreducible R) (hRM : R.Monic)
    (hS : Irreducible S) (hSM : S.Monic)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hPS : P ≠ S)
    (hQR : Q ≠ R) (hQS : Q ≠ S) (hRS : R ≠ S) :
    d = multiplicity S (geomSum P a) +
      multiplicity S (geomSum Q b) + multiplicity S (geomSum R c) := by
  let G := S ^ d * (P ^ a * Q ^ b * R ^ c)
  have hFG : P ^ a * (Q ^ b * R ^ c * S ^ d) = G := by ring
  have hG0 : G ≠ 0 := fun hz => hF (hFG.trans hz)
  have hPG : OddPerfectPolynomial G hG0 := hPerfect.cast hFG
  exact exponent_conservation_P_of_oddPerfect_four_pow d a b c hPG
    hS hSM hP hPM hQ hQM hR hRM
    (fun h => hPS h.symm) (fun h => hQS h.symm) (fun h => hRS h.symm) hPQ hPR hQR

/-- 一般有限乘积的重数加法，用于逐条读取四个局部和。 -/
theorem multiplicity_mul_three (X : F2Poly) (hX : Irreducible X)
    {A B C : F2Poly} (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) :
    multiplicity X (A * B * C) =
      multiplicity X A + multiplicity X B + multiplicity X C := by
  rw [polynomialMultiplicity_mul X hX (mul_ne_zero hA hB) hC,
    polynomialMultiplicity_mul X hX hA hB]

end

end FormalDerivativeSylvester
