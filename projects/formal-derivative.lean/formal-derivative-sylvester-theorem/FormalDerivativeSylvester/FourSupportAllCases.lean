import FormalDerivativeSylvester.CaseThreeClosed
import FormalDerivativeSylvester.FourPrimeCasesClosed
import FormalDerivativeSylvester.FourSupportRepresentatives
import FormalDerivativeSylvester.FourSupportDegreeConfiguration

set_option maxHeartbeats 12800000

/-!
# 四支撑奇完全多项式的完整排除

最小度集合的偶数基数把四支撑分为全同度与两个最小点两类。
全同度走 Case 1；两个最小点为 `P,Q`，另外两点 `R,S` 按次数比较：
相等走 Case 2，严格不等则交换次序后走 Case 3。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

variable {P Q R S F : F2Poly}

/-- 指定四点的次数链满足 Case 3 时，从支持集直接得到矛盾。 -/
theorem no_four_support_case3_of_degree_chain
    (hF0 : F ≠ 0) (hPerfect : OddPerfectPolynomial F hF0)
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hR : Irreducible R) (hRM : R.Monic)
    (hS : Irreducible S) (hSM : S.Monic)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hPS : P ≠ S)
    (hQR : Q ≠ R) (hQS : Q ≠ S) (hRS : R ≠ S)
    (hsupport : primeSupport F = {P, Q, R, S})
    (hPQdeg : P.natDegree = Q.natDegree)
    (hPRlt : P.natDegree < R.natDegree)
    (hRSlt : R.natDegree < S.natDegree) : False := by
  obtain ⟨a, b, c, d, hFpow, ha0, hb0, hc0, hd0⟩ :=
    exists_even_four_pow_of_support hF0 hPerfect
      hP hPM hQ hQM hR hRM hS hSM hPQ hPR hPS hQR hQS hRS hsupport
  let G := P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c) * S ^ (2 * d))
  have hFG : F = G := hFpow
  have hG0 : G ≠ 0 := by rw [← hFG]; exact hF0
  have hPerfectG : OddPerfectPolynomial G hG0 := hPerfect.cast hFG
  obtain ⟨b1, c1, d1, a2, c2, d2, a3, b3, d3, a4, b4, c4,
    hE1, hE2, hE3, hE4⟩ := exists_four_local_equations hPerfectG
      hP hPM hQ hQM hR hRM hS hSM hPQ hPR hPS hQR hQS hRS
  exact no_case3_local_system (hF := hG0) hPerfectG
    hP hPM hQ hQM hR hRM hS hSM hPQ hPR hPS hQR hQS hRS
    hPQdeg hPRlt hRSlt ha0 hb0 hc0 hd0 hE1 hE2 hE3 hE4

/-- **恰有四个不同素因子的奇完全多项式不存在。** -/
theorem no_four_support_oddPerfect
    (hF0 : F ≠ 0) (hPerfect : OddPerfectPolynomial F hF0)
    (hcard : (primeSupport F).card = 4) : False := by
  have heven := even_card_minimalDegreePrimes hF0 hPerfect
  obtain hconfig := four_support_degree_configuration hF0 hPerfect hcard heven
  rcases hconfig with hAllSame | hTwoMin
  · exact no_sameDegree_four_support_oddPerfect hF0 hPerfect hcard (by
      intro X hX Y hY
      rw [hAllSame X hX, hAllSame Y hY])
  · obtain ⟨P, Q, R, S, hPQ, hPR, hPS, hQR, hQS, hRS, hsupport,
      _hPmin, _hQmin, hRcomp, hScomp, hPdeg, hQdeg, hPRlt, hPSlt⟩ := hTwoMin
    have hPQdeg : P.natDegree = Q.natDegree := by rw [hPdeg, hQdeg]
    have hPcomp : P ∈ primeSupport F := by rw [hsupport]; simp
    have hQcomp : Q ∈ primeSupport F := by rw [hsupport]; simp
    obtain ⟨hPirr, hPM, _⟩ := prime_data_of_mem_primeSupport hF0 hPcomp
    obtain ⟨hQirr, hQM, _⟩ := prime_data_of_mem_primeSupport hF0 hQcomp
    obtain ⟨hRirr, hRM, _⟩ := prime_data_of_mem_primeSupport hF0 hRcomp
    obtain ⟨hSirr, hSM, _⟩ := prime_data_of_mem_primeSupport hF0 hScomp
    rcases lt_trichotomy R.natDegree S.natDegree with hRSlt | hRSeq | hSRlt
    · exact no_four_support_case3_of_degree_chain hF0 hPerfect
        hPirr hPM hQirr hQM hRirr hRM hSirr hSM
        hPQ hPR hPS hQR hQS hRS hsupport hPQdeg hPRlt hRSlt
    · exact no_case1_or_case2_four_support_oddPerfect hF0 hPerfect
        hPirr hPM hQirr hQM hRirr hRM hSirr hSM
        hPQ hPR hPS hQR hQS hRS hsupport (Or.inr ⟨hPQdeg, hPRlt, hRSeq⟩)
    · have hsupport' : primeSupport F = {P, Q, S, R} := by
        rw [hsupport]
        ext Y
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto
      exact no_four_support_case3_of_degree_chain hF0 hPerfect
        (R := S) (S := R) hPirr hPM hQirr hQM hSirr hSM hRirr hRM
        hPQ hPS hPR hQS hQR (fun h => hRS h.symm)
        hsupport' hPQdeg hPSlt hSRlt

end

end FormalDerivativeSylvester
