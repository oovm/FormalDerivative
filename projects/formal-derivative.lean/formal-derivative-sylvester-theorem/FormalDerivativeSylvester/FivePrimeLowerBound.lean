import FormalDerivativeSylvester.ThreeSupportDegreeConfiguration
import FormalDerivativeSylvester.FourSupportAllCases

/-!
# 奇完全多项式的五素因子下界

已经证明三支撑与四支撑均不可能，而既有的三因子存在性定理给出
`3 ≤ (primeSupport F).card`。因此支撑基数至少为五。
这只是下界，不排除五因子或更多因子的候选。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

/-- **若奇完全多项式存在，则至少有五个不同不可约因子。** -/
theorem oddPerfect_card_primeSupport_ge_five
    {F : F2Poly} (hF0 : F ≠ 0) (hPerfect : OddPerfectPolynomial F hF0) :
    5 ≤ (primeSupport F).card := by
  obtain ⟨P, Q, R, hPirr, hPM, hPdvd, hQirr, hQM, hQdvd, hPQ,
    hRirr, hRM, hRdvd, hRP, hRQ⟩ :=
    oddPerfect_exists_three_distinct_primes hPerfect
  have hPmem : P ∈ primeSupport F := by
    rw [mem_primeSupport]
    exact (Polynomial.mem_normalizedFactors_iff hF0).mpr ⟨hPirr, hPM, hPdvd⟩
  have hQmem : Q ∈ primeSupport F := by
    rw [mem_primeSupport]
    exact (Polynomial.mem_normalizedFactors_iff hF0).mpr ⟨hQirr, hQM, hQdvd⟩
  have hRmem : R ∈ primeSupport F := by
    rw [mem_primeSupport]
    exact (Polynomial.mem_normalizedFactors_iff hF0).mpr ⟨hRirr, hRM, hRdvd⟩
  have hQR : Q ≠ R := fun h => hRQ h.symm
  have hPR : P ≠ R := fun h => hRP h.symm
  have hsubset : ({P, Q, R} : Finset F2Poly) ⊆ primeSupport F := by
    intro X hX
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl | rfl <;> assumption
  have hcard3 : ({P, Q, R} : Finset F2Poly).card = 3 := by
    simp [hPQ, hPR, hQR]
  have hge3 : 3 ≤ (primeSupport F).card := by
    rw [← hcard3]
    exact Finset.card_le_card hsubset
  by_contra hlt
  have hcard34 : (primeSupport F).card = 3 ∨ (primeSupport F).card = 4 := by omega
  rcases hcard34 with hcard | hcard
  · exact no_three_support_oddPerfect hF0 hPerfect hcard
  · exact no_four_support_oddPerfect hF0 hPerfect hcard

end

end FormalDerivativeSylvester
