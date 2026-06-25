import FormalDerivativeSylvester.FourSquareCase
import FormalDerivativeSylvester.ExponentConservation
import FormalDerivativeSylvester.FourPrimeSupport

set_option maxHeartbeats 6400000

/-!
# 四素因子的文献 Case 1

四个首一不可约因子同度时，奇完全性先把每个原指数写成偶数，再把相应的
局部几何和写成另外三个素幂的乘积。同度平方排斥与次数比较迫使每个原指数
都是 `2`，于是四个局部和均为二次几何和。最后调用四行双向排斥的组合矛盾。

本文件还提供从 `X ∣ F` 恢复正指数的入口，避免把 `0 < a` 等作为最终前提。
-/

namespace FormalDerivativeSylvester

open Polynomial UniqueFactorizationMonoid

noncomputable section

/-- 单个素位的局部方程在同度条件下迫使原指数为 `2`，并返回二次方程。 -/
theorem local_quadratic_and_exponent_eq_two_of_oddPerfect_four_pow
    {X Y Z W : F2Poly} {a b c d : ℕ}
    {hF : X ^ a * (Y ^ b * Z ^ c * W ^ d) ≠ 0}
    (hPerfect : OddPerfectPolynomial (X ^ a * (Y ^ b * Z ^ c * W ^ d)) hF)
    (hX : Irreducible X) (hXM : X.Monic)
    (hY : Irreducible Y) (hYM : Y.Monic)
    (hZ : Irreducible Z) (hZM : Z.Monic)
    (hW : Irreducible W) (hWM : W.Monic)
    (hXY : X ≠ Y) (hXZ : X ≠ Z) (hXW : X ≠ W)
    (hYZ : Y ≠ Z) (hYW : Y ≠ W) (hZW : Z ≠ W)
    (hXYdeg : X.natDegree = Y.natDegree)
    (hXZdeg : X.natDegree = Z.natDegree)
    (hXWdeg : X.natDegree = W.natDegree)
    (ha0 : 0 < a) :
    ∃ u v w : ℕ, geomSum X 2 = Y ^ u * Z ^ v * W ^ w ∧ a = 2 := by
  have hmassoc : X ^ a * Y ^ b * Z ^ c * W ^ d =
      X ^ a * (Y ^ b * Z ^ c * W ^ d) := by ring
  have hevenA : Even a := by
    have hE := oddPerfect_multiplicity_even hPerfect hX
    rw [← hmassoc] at hE
    rwa [multiplicity_P_four_pow hX hXM hY hYM hZ hZM hW hWM
      hXY hXZ hXW a b c d] at hE
  obtain ⟨n, hnA⟩ := hevenA
  have haEq : a = 2 * n := by omega
  have hn0 : 0 < n := by omega
  obtain ⟨u, v, w, hEq⟩ := exists_geomSum_eq_three_pow_of_oddPerfect_four_pow
    a b c d hPerfect hX hXM hY hYM hZ hZM hW hWM
    hXY hXZ hXW hYZ hYW hZW
  rw [haEq] at hEq
  have hn1 : n = 1 := exponent_n_eq_one_of_geomSum_eq_three_pow_same_degree
    hX hXM hY hYM hZ hZM hW hWM hXY hXZ hXW
    hXYdeg hXZdeg hXWdeg hn0 hEq
  have ha2 : a = 2 := by omega
  have hEq2 : geomSum X 2 = Y ^ u * Z ^ v * W ^ w := by
    rw [hn1] at hEq
    simpa using hEq
  exact ⟨u, v, w, hEq2, ha2⟩

/-- `Q` 在四素幂乘积中的重数为 `b`。 -/
theorem multiplicity_Q_four_pow
    {P Q R S : F2Poly}
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hR : Irreducible R) (hRM : R.Monic)
    (hS : Irreducible S) (hSM : S.Monic)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hPS : P ≠ S)
    (hQR : Q ≠ R) (hQS : Q ≠ S) (hRS : R ≠ S)
    (a b c d : ℕ) :
    multiplicity Q (P ^ a * (Q ^ b * R ^ c * S ^ d)) = b := by
  have hFG : P ^ a * (Q ^ b * R ^ c * S ^ d) =
      Q ^ b * (P ^ a * R ^ c * S ^ d) := by ring
  rw [hFG]
  rw [show Q ^ b * (P ^ a * R ^ c * S ^ d) =
      Q ^ b * P ^ a * R ^ c * S ^ d by ring]
  exact multiplicity_P_four_pow hQ hQM hP hPM hR hRM hS hSM
    (fun h => hPQ h.symm) hQR hQS b a c d

/-- `R` 在四素幂乘积中的重数为 `c`。 -/
theorem multiplicity_R_four_pow
    {P Q R S : F2Poly}
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hR : Irreducible R) (hRM : R.Monic)
    (hS : Irreducible S) (hSM : S.Monic)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hPS : P ≠ S)
    (hQR : Q ≠ R) (hQS : Q ≠ S) (hRS : R ≠ S)
    (a b c d : ℕ) :
    multiplicity R (P ^ a * (Q ^ b * R ^ c * S ^ d)) = c := by
  have hFG : P ^ a * (Q ^ b * R ^ c * S ^ d) =
      R ^ c * (P ^ a * Q ^ b * S ^ d) := by ring
  rw [hFG]
  rw [show R ^ c * (P ^ a * Q ^ b * S ^ d) =
      R ^ c * P ^ a * Q ^ b * S ^ d by ring]
  exact multiplicity_P_four_pow hR hRM hP hPM hQ hQM hS hSM
    (fun h => hPR h.symm) (fun h => hQR h.symm) hRS c a b d

/-- `S` 在四素幂乘积中的重数为 `d`。 -/
theorem multiplicity_S_four_pow
    {P Q R S : F2Poly}
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hR : Irreducible R) (hRM : R.Monic)
    (hS : Irreducible S) (hSM : S.Monic)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hPS : P ≠ S)
    (hQR : Q ≠ R) (hQS : Q ≠ S) (hRS : R ≠ S)
    (a b c d : ℕ) :
    multiplicity S (P ^ a * (Q ^ b * R ^ c * S ^ d)) = d := by
  have hFG : P ^ a * (Q ^ b * R ^ c * S ^ d) =
      S ^ d * (P ^ a * Q ^ b * R ^ c) := by ring
  rw [hFG]
  rw [show S ^ d * (P ^ a * Q ^ b * R ^ c) =
      S ^ d * P ^ a * Q ^ b * R ^ c by ring]
  exact multiplicity_P_four_pow hS hSM hP hPM hQ hQM hR hRM
    (fun h => hPS h.symm) (fun h => hQS h.symm) (fun h => hRS h.symm)
    d a b c

section Main

variable {P Q R S : F2Poly} {a b c d : ℕ}
variable {hF : P ^ a * (Q ^ b * R ^ c * S ^ d) ≠ 0}

/-- **同度四素因子 Case 1。** 四个指数均为正时，奇完全候选不可能存在。 -/
theorem no_sameDegree_four_pow_oddPerfect
    (hPerfect : OddPerfectPolynomial (P ^ a * (Q ^ b * R ^ c * S ^ d)) hF)
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hR : Irreducible R) (hRM : R.Monic)
    (hS : Irreducible S) (hSM : S.Monic)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hPS : P ≠ S)
    (hQR : Q ≠ R) (hQS : Q ≠ S) (hRS : R ≠ S)
    (hPQdeg : P.natDegree = Q.natDegree)
    (hPRdeg : P.natDegree = R.natDegree)
    (hPSdeg : P.natDegree = S.natDegree)
    (ha0 : 0 < a) (hb0 : 0 < b) (hc0 : 0 < c) (hd0 : 0 < d) : False := by
  obtain ⟨b1, c1, d1, hEqP, _ha2⟩ :=
    local_quadratic_and_exponent_eq_two_of_oddPerfect_four_pow
      hPerfect hP hPM hQ hQM hR hRM hS hSM
      hPQ hPR hPS hQR hQS hRS hPQdeg hPRdeg hPSdeg ha0

  let GQ := Q ^ b * (P ^ a * R ^ c * S ^ d)
  have hFGQ : P ^ a * (Q ^ b * R ^ c * S ^ d) = GQ := by ring
  have hGQ0 : GQ ≠ 0 := by
    intro hz
    exact hF (hFGQ.trans hz)
  have hPerfectQ : OddPerfectPolynomial GQ hGQ0 := hPerfect.cast hFGQ
  have hQRdeg : Q.natDegree = R.natDegree := hPQdeg.symm.trans hPRdeg
  have hQSdeg : Q.natDegree = S.natDegree := hPQdeg.symm.trans hPSdeg
  obtain ⟨a2, c2, d2, hEqQ, _hb2⟩ :=
    local_quadratic_and_exponent_eq_two_of_oddPerfect_four_pow
      hPerfectQ hQ hQM hP hPM hR hRM hS hSM
      (fun h => hPQ h.symm) hQR hQS hPR hPS hRS
      hPQdeg.symm hQRdeg hQSdeg hb0

  let GR := R ^ c * (P ^ a * Q ^ b * S ^ d)
  have hFGR : P ^ a * (Q ^ b * R ^ c * S ^ d) = GR := by ring
  have hGR0 : GR ≠ 0 := by
    intro hz
    exact hF (hFGR.trans hz)
  have hPerfectR : OddPerfectPolynomial GR hGR0 := hPerfect.cast hFGR
  have hRQdeg : R.natDegree = Q.natDegree := hPRdeg.symm.trans hPQdeg
  have hRSdeg : R.natDegree = S.natDegree := hPRdeg.symm.trans hPSdeg
  obtain ⟨a3, b3, d3, hEqR, _hc2⟩ :=
    local_quadratic_and_exponent_eq_two_of_oddPerfect_four_pow
      hPerfectR hR hRM hP hPM hQ hQM hS hSM
      (fun h => hPR h.symm) (fun h => hQR h.symm) hRS
      hPQ hPS hQS hPRdeg.symm hRQdeg hRSdeg hc0

  let GS := S ^ d * (P ^ a * Q ^ b * R ^ c)
  have hFGS : P ^ a * (Q ^ b * R ^ c * S ^ d) = GS := by ring
  have hGS0 : GS ≠ 0 := by
    intro hz
    exact hF (hFGS.trans hz)
  have hPerfectS : OddPerfectPolynomial GS hGS0 := hPerfect.cast hFGS
  have hSQdeg : S.natDegree = Q.natDegree := hPSdeg.symm.trans hPQdeg
  have hSRdeg : S.natDegree = R.natDegree := hPSdeg.symm.trans hPRdeg
  obtain ⟨a4, b4, c4, hEqS, _hd2⟩ :=
    local_quadratic_and_exponent_eq_two_of_oddPerfect_four_pow
      hPerfectS hS hSM hP hPM hQ hQM hR hRM
      (fun h => hPS h.symm) (fun h => hQS h.symm) (fun h => hRS h.symm)
      hPQ hPR hQR hPSdeg.symm hSQdeg hSRdeg hd0

  exact no_sameDegree_four_local_quadratic_system
    hP hPM hQ hQM hR hRM hS hSM
    hPQ hPR hPS hQR hQS hRS hPQdeg hPRdeg hPSdeg
    hEqP hEqQ hEqR hEqS

/-- 由四个素位确实整除 `F` 恢复指数为正，再排除同度四素幂奇完全多项式。 -/
theorem no_sameDegree_four_pow_oddPerfect_of_dvd
    (hPerfect : OddPerfectPolynomial (P ^ a * (Q ^ b * R ^ c * S ^ d)) hF)
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hR : Irreducible R) (hRM : R.Monic)
    (hS : Irreducible S) (hSM : S.Monic)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hPS : P ≠ S)
    (hQR : Q ≠ R) (hQS : Q ≠ S) (hRS : R ≠ S)
    (hPQdeg : P.natDegree = Q.natDegree)
    (hPRdeg : P.natDegree = R.natDegree)
    (hPSdeg : P.natDegree = S.natDegree)
    (hPdvd : P ∣ P ^ a * (Q ^ b * R ^ c * S ^ d))
    (hQdvd : Q ∣ P ^ a * (Q ^ b * R ^ c * S ^ d))
    (hRdvd : R ∣ P ^ a * (Q ^ b * R ^ c * S ^ d))
    (hSdvd : S ∣ P ^ a * (Q ^ b * R ^ c * S ^ d)) : False := by
  have hPfin : FiniteMultiplicity P (P ^ a * (Q ^ b * R ^ c * S ^ d)) :=
    FiniteMultiplicity.of_not_isUnit (prime_of_irreducible hP).not_isUnit hF
  have hQfin : FiniteMultiplicity Q (P ^ a * (Q ^ b * R ^ c * S ^ d)) :=
    FiniteMultiplicity.of_not_isUnit (prime_of_irreducible hQ).not_isUnit hF
  have hRfin : FiniteMultiplicity R (P ^ a * (Q ^ b * R ^ c * S ^ d)) :=
    FiniteMultiplicity.of_not_isUnit (prime_of_irreducible hR).not_isUnit hF
  have hSfin : FiniteMultiplicity S (P ^ a * (Q ^ b * R ^ c * S ^ d)) :=
    FiniteMultiplicity.of_not_isUnit (prime_of_irreducible hS).not_isUnit hF
  have hmassoc : P ^ a * Q ^ b * R ^ c * S ^ d =
      P ^ a * (Q ^ b * R ^ c * S ^ d) := by ring
  have ha0 : 0 < a := by
    have hpos := multiplicity_pos_of_dvd hPdvd hPfin
    rw [← hmassoc] at hpos
    rwa [multiplicity_P_four_pow hP hPM hQ hQM hR hRM hS hSM
      hPQ hPR hPS a b c d] at hpos
  have hb0 : 0 < b := by
    have hpos := multiplicity_pos_of_dvd hQdvd hQfin
    rwa [multiplicity_Q_four_pow hP hPM hQ hQM hR hRM hS hSM
      hPQ hPR hPS hQR hQS hRS a b c d] at hpos
  have hc0 : 0 < c := by
    have hpos := multiplicity_pos_of_dvd hRdvd hRfin
    rwa [multiplicity_R_four_pow hP hPM hQ hQM hR hRM hS hSM
      hPQ hPR hPS hQR hQS hRS a b c d] at hpos
  have hd0 : 0 < d := by
    have hpos := multiplicity_pos_of_dvd hSdvd hSfin
    rwa [multiplicity_S_four_pow hP hPM hQ hQM hR hRM hS hSM
      hPQ hPR hPS hQR hQS hRS a b c d] at hpos
  exact no_sameDegree_four_pow_oddPerfect hPerfect
    hP hPM hQ hQM hR hRM hS hSM
    hPQ hPR hPS hQR hQS hRS hPQdeg hPRdeg hPSdeg ha0 hb0 hc0 hd0

/-- 用规范因子表的成员关系替代显式整除前提的便捷入口。 -/
theorem no_sameDegree_four_pow_oddPerfect_of_mem_normalizedFactors
    (hPerfect : OddPerfectPolynomial (P ^ a * (Q ^ b * R ^ c * S ^ d)) hF)
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hR : Irreducible R) (hRM : R.Monic)
    (hS : Irreducible S) (hSM : S.Monic)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hPS : P ≠ S)
    (hQR : Q ≠ R) (hQS : Q ≠ S) (hRS : R ≠ S)
    (hPQdeg : P.natDegree = Q.natDegree)
    (hPRdeg : P.natDegree = R.natDegree)
    (hPSdeg : P.natDegree = S.natDegree)
    (hPmem : P ∈ normalizedFactors (P ^ a * (Q ^ b * R ^ c * S ^ d)))
    (hQmem : Q ∈ normalizedFactors (P ^ a * (Q ^ b * R ^ c * S ^ d)))
    (hRmem : R ∈ normalizedFactors (P ^ a * (Q ^ b * R ^ c * S ^ d)))
    (hSmem : S ∈ normalizedFactors (P ^ a * (Q ^ b * R ^ c * S ^ d))) : False := by
  exact no_sameDegree_four_pow_oddPerfect_of_dvd hPerfect
    hP hPM hQ hQM hR hRM hS hSM
    hPQ hPR hPS hQR hQS hRS hPQdeg hPRdeg hPSdeg
    (dvd_of_mem_normalizedFactors hPmem)
    (dvd_of_mem_normalizedFactors hQmem)
    (dvd_of_mem_normalizedFactors hRmem)
    (dvd_of_mem_normalizedFactors hSmem)

/-- 四支撑集合给出四素幂分解；指数为规范因子表中的重数。 -/
theorem exists_four_pow_of_card_primeSupport_eq_four
    {F : F2Poly} (hF0 : F ≠ 0) (hFM : F.Monic)
    (hcard : (primeSupport F).card = 4) :
    ∃ P Q R S : F2Poly, ∃ a b c d : ℕ,
      F = P ^ a * (Q ^ b * R ^ c * S ^ d) ∧
      P ≠ Q ∧ P ≠ R ∧ P ≠ S ∧ Q ≠ R ∧ Q ≠ S ∧ R ≠ S ∧
      P.Monic ∧ Q.Monic ∧ R.Monic ∧ S.Monic ∧
      Irreducible P ∧ Irreducible Q ∧ Irreducible R ∧ Irreducible S ∧
      P ∈ normalizedFactors F ∧ Q ∈ normalizedFactors F ∧
      R ∈ normalizedFactors F ∧ S ∈ normalizedFactors F := by
  obtain ⟨P, Q, R, S, hPQ, hPR, hPS, hQR, hQS, hRS,
    hPM, hQM, hRM, hSM, hPirr, hQirr, hRirr, hSirr,
    hPdvd, hQdvd, hRdvd, hSdvd, hsupport⟩ :=
    exists_four_primes_of_card_primeSupport_eq_four hF0 hcard
  obtain ⟨a, b, c, d, hFpow⟩ :=
    eq_four_pow_of_support_subset hPirr hPM hQirr hQM hRirr hRM hSirr hSM
      hPQ hPR hPS hQR hQS hRS hF0 hFM hsupport
  have hPmem : P ∈ normalizedFactors F :=
    (Polynomial.mem_normalizedFactors_iff hF0).mpr ⟨hPirr, hPM, hPdvd⟩
  have hQmem : Q ∈ normalizedFactors F :=
    (Polynomial.mem_normalizedFactors_iff hF0).mpr ⟨hQirr, hQM, hQdvd⟩
  have hRmem : R ∈ normalizedFactors F :=
    (Polynomial.mem_normalizedFactors_iff hF0).mpr ⟨hRirr, hRM, hRdvd⟩
  have hSmem : S ∈ normalizedFactors F :=
    (Polynomial.mem_normalizedFactors_iff hF0).mpr ⟨hSirr, hSM, hSdvd⟩
  exact ⟨P, Q, R, S, a, b, c, d, hFpow, hPQ, hPR, hPS, hQR, hQS, hRS,
    hPM, hQM, hRM, hSM, hPirr, hQirr, hRirr, hSirr, hPmem, hQmem, hRmem, hSmem⟩

/-- **Case 1 的实际候选入口。** 四互异素因子同度时，不存在奇完全多项式。 -/
theorem no_sameDegree_four_support_oddPerfect
    {F : F2Poly} (hF0 : F ≠ 0) (hPerfect : OddPerfectPolynomial F hF0)
    (hcard : (primeSupport F).card = 4)
    (hdeg : ∀ P ∈ primeSupport F, ∀ Q ∈ primeSupport F, P.natDegree = Q.natDegree) :
    False := by
  obtain ⟨P, Q, R, S, a, b, c, d, hFpow, hPQ, hPR, hPS, hQR, hQS, hRS,
    hPM, hQM, hRM, hSM, hPirr, hQirr, hRirr, hSirr, hPmem, hQmem, hRmem, hSmem⟩ :=
    exists_four_pow_of_card_primeSupport_eq_four hF0 hPerfect.monic hcard
  have hPcomp : P ∈ primeSupport F := mem_primeSupport.mpr hPmem
  have hQcomp : Q ∈ primeSupport F := mem_primeSupport.mpr hQmem
  have hRcomp : R ∈ primeSupport F := mem_primeSupport.mpr hRmem
  have hScomp : S ∈ primeSupport F := mem_primeSupport.mpr hSmem
  have hPQdeg := hdeg P hPcomp Q hQcomp
  have hPRdeg := hdeg P hPcomp R hRcomp
  have hPSdeg := hdeg P hPcomp S hScomp
  have hF0' : P ^ a * (Q ^ b * R ^ c * S ^ d) ≠ 0 := by
    intro hz
    exact hF0 (hFpow.trans hz)
  have hPerfect' : OddPerfectPolynomial (P ^ a * (Q ^ b * R ^ c * S ^ d)) hF0' :=
    hPerfect.cast hFpow
  have hPmem' : P ∈ normalizedFactors (P ^ a * (Q ^ b * R ^ c * S ^ d)) := by
    rw [← hFpow]
    exact hPmem
  have hQmem' : Q ∈ normalizedFactors (P ^ a * (Q ^ b * R ^ c * S ^ d)) := by
    rw [← hFpow]
    exact hQmem
  have hRmem' : R ∈ normalizedFactors (P ^ a * (Q ^ b * R ^ c * S ^ d)) := by
    rw [← hFpow]
    exact hRmem
  have hSmem' : S ∈ normalizedFactors (P ^ a * (Q ^ b * R ^ c * S ^ d)) := by
    rw [← hFpow]
    exact hSmem
  exact no_sameDegree_four_pow_oddPerfect_of_mem_normalizedFactors hPerfect'
    hPirr hPM hQirr hQM hRirr hRM hSirr hSM
    hPQ hPR hPS hQR hQS hRS hPQdeg hPRdeg hPSdeg hPmem' hQmem' hRmem' hSmem'

end Main

end

end FormalDerivativeSylvester
