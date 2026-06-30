import FormalDerivativeSylvester.CaseTwo

/-!
# 已闭合的四因子主分支：Case 1 与 Case 2

本文件只合并两个已有结果，不添加新的数学论证：
四点全同度时走 Case 1；`deg P=deg Q<deg R=deg S` 时走 Case 2。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

/-- **Case 1 ∪ Case 2 的规范支撑排除。** -/
theorem no_case1_or_case2_four_support_oddPerfect
    {F : F2Poly} (hF0 : F ≠ 0) (hPerfect : OddPerfectPolynomial F hF0)
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hR : Irreducible R) (hRM : R.Monic)
    (hS : Irreducible S) (hSM : S.Monic)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hPS : P ≠ S)
    (hQR : Q ≠ R) (hQS : Q ≠ S) (hRS : R ≠ S)
    (hsupport : primeSupport F = {P, Q, R, S})
    (hdeg :
      (P.natDegree = Q.natDegree ∧ P.natDegree = R.natDegree ∧
        P.natDegree = S.natDegree) ∨
      (P.natDegree = Q.natDegree ∧ P.natDegree < R.natDegree ∧
        R.natDegree = S.natDegree)) : False := by
  have hcard : (primeSupport F).card = 4 := by
    rw [hsupport]
    simp [hPQ, hPR, hPS, hQR, hQS, hRS]
  rcases hdeg with ⟨hPQdeg, hPRdeg, hPSdeg⟩ | ⟨hPQdeg, hPRlt, hRSdeg⟩
  · exact no_sameDegree_four_support_oddPerfect
      hF0 hPerfect hcard (by
        intro X hX Y hY
        rw [hsupport] at hX hY
        simp only [Finset.mem_insert, Finset.mem_singleton] at hX hY
        rcases hX with rfl | rfl | rfl | rfl <;>
          rcases hY with rfl | rfl | rfl | rfl <;> omega)
  · exact no_degreeSplit_four_support_oddPerfect
      hF0 hPerfect hP hPM hQ hQM hR hRM hS hSM
      hPQ hPR hPS hQR hQS hRS hsupport hPQdeg hPRlt hRSdeg

end

end FormalDerivativeSylvester
