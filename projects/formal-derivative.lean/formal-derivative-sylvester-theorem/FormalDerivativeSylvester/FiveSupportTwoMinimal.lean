import FormalDerivativeSylvester.FiveFourMinimalSupport
import FormalDerivativeSylvester.FiveSupportDegreeConfiguration

/-!
# 五支撑问题归约到两最小度情形

最小度分类原有两类。四最小点类已由 `no_four_minimal_five_support_oddPerfect`
排除，因此任何五支撑奇完全多项式都必须属于两最小度类：
两个同度最小点 `P,Q`，以及三个严格较大的支撑点 `R,S,T`。
本文件只做分类与矛盾分派，不声称两最小度类已排除。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

/-- 五支撑候选的剩余必要形状恰为两最小度配置。 -/
theorem exists_two_minimal_of_five_support_oddPerfect
    {F : F2Poly} (hF0 : F ≠ 0) (hPerfect : OddPerfectPolynomial F hF0)
    (hcard : (primeSupport F).card = 5) :
    ∃ P Q R S T : F2Poly,
      primeSupport F = {P, Q, R, S, T} ∧
      P ≠ Q ∧ P ≠ R ∧ P ≠ S ∧ P ≠ T ∧
      Q ≠ R ∧ Q ≠ S ∧ Q ≠ T ∧ R ≠ S ∧ R ≠ T ∧ S ≠ T ∧
      P ∈ minimalDegreePrimes F ∧ Q ∈ minimalDegreePrimes F ∧
      R ∈ primeSupport F ∧ S ∈ primeSupport F ∧ T ∈ primeSupport F ∧
      P.natDegree = minPrimeDegree F ∧ Q.natDegree = minPrimeDegree F ∧
      P.natDegree < R.natDegree ∧ P.natDegree < S.natDegree ∧
      P.natDegree < T.natDegree := by
  rcases five_support_degree_configuration hF0 hPerfect hcard with htwo | hfour
  · exact htwo
  · obtain ⟨P, Q, R, S, T, hsupport, hPQ, hPR, hPS, hPT,
      hQR, hQS, hQT, hRS, hRT, hST, _hPmin, _hQmin, _hRmin, _hSmin, _hTcomp,
      hPdeg, hQdeg, hRdeg, hSdeg, hPTlt⟩ := hfour
    have hPQdeg : P.natDegree = Q.natDegree := hPdeg.trans hQdeg.symm
    have hPRdeg : P.natDegree = R.natDegree := hPdeg.trans hRdeg.symm
    have hPSdeg : P.natDegree = S.natDegree := hPdeg.trans hSdeg.symm
    exact False.elim (no_four_minimal_five_support_oddPerfect
      hF0 hPerfect hsupport hPQ hPR hPS hPT hQR hQS hQT hRS hRT hST
      hPQdeg hPRdeg hPSdeg hPTlt)

end

end FormalDerivativeSylvester
