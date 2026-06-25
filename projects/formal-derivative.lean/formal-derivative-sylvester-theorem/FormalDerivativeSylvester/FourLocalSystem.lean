import FormalDerivativeSylvester.FourPrimeCaseOne

/-!
# 四素因子候选的四行局部 Euler 系统

把四个原指数预先写成 `2*a, 2*b, 2*c, 2*d`。完全性的乘积公式分别说明
每个 `geomSum` 只由另外三个素位的幂组成。本文件只负责取出这十二个右侧
指数及四个等式，不附加任何次数配置，因而可在 Case 2、Case 3 中复用。
-/

namespace FormalDerivativeSylvester

open Polynomial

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

end

end FormalDerivativeSylvester
