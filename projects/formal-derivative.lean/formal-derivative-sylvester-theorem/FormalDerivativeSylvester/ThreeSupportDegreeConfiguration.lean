import FormalDerivativeSylvester.FourSupportDegreeConfiguration

/-!
# 三支撑的最小度分类

与四支撑不同，三支撑时最小度集合的偶数基数和非空性直接迫使
`M.card=2`。因此可记两个最小素因子为 `P,Q`，剩下的 `R` 次数严格更大。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

/-- 三支撑必为 `deg P=deg Q<deg R`，其中 `{P,Q,R}` 是规范支撑。 -/
theorem three_support_degree_configuration
    {F : F2Poly} (hF0 : F ≠ 0) (hPerfect : OddPerfectPolynomial F hF0)
    (hcard : (primeSupport F).card = 3) :
    ∃ P Q R : F2Poly,
      P ≠ Q ∧ P ≠ R ∧ Q ≠ R ∧
      primeSupport F = {P, Q, R} ∧
      P ∈ minimalDegreePrimes F ∧ Q ∈ minimalDegreePrimes F ∧
      R ∈ primeSupport F ∧
      P.natDegree = minPrimeDegree F ∧ Q.natDegree = minPrimeDegree F ∧
      P.natDegree < R.natDegree := by
  let M := minimalDegreePrimes F
  have hMsub : M ⊆ primeSupport F := Finset.filter_subset _ _
  have hMcardle : M.card ≤ 3 := by
    rw [← hcard]
    exact Finset.card_le_card hMsub
  have hMnonempty : M.Nonempty :=
    minimalDegreePrimes_nonempty hF0 hPerfect.monic hPerfect.nonconstant
  have hMpos : 0 < M.card := Finset.card_pos.mpr hMnonempty
  have hMeven : Even M.card := even_card_minimalDegreePrimes hF0 hPerfect
  obtain ⟨k, hk⟩ := hMeven
  have hM2 : M.card = 2 := by omega
  obtain ⟨P, Q, hPQ, hMeq⟩ := Finset.card_eq_two.mp hM2
  have hPmin : P ∈ M := by rw [hMeq]; simp
  have hQmin : Q ∈ M := by rw [hMeq]; simp
  have hPcomp := hMsub hPmin
  have hQcomp := hMsub hQmin
  let U := primeSupport F \ M
  have hUcard : U.card = 1 := by
    have hcardUnion : (M ∪ U).card = 3 := by
      rw [Finset.union_sdiff_of_subset hMsub, hcard]
    have hdisj : Disjoint M U := Finset.disjoint_sdiff
    rw [Finset.card_union_of_disjoint hdisj, hM2] at hcardUnion
    omega
  obtain ⟨R, hUeq⟩ := Finset.card_eq_one.mp hUcard
  have hRU : R ∈ U := by rw [hUeq]; simp
  have hRcomp : R ∈ primeSupport F := (Finset.mem_sdiff.mp hRU).1
  have hRnotM : R ∉ M := (Finset.mem_sdiff.mp hRU).2
  have hsupport : primeSupport F = {P, Q, R} := by
    calc
      primeSupport F = M ∪ U := (Finset.union_sdiff_of_subset hMsub).symm
      _ = {P, Q} ∪ {R} := by rw [show M = {P, Q} from hMeq, show U = {R} from hUeq]
      _ = {P, Q, R} := by ext X; simp only [Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton]; tauto
  have hPR : P ≠ R := by
    intro h; subst R; exact hRnotM hPmin
  have hQR : Q ≠ R := by
    intro h; subst R; exact hRnotM hQmin
  have hPdeg := (Finset.mem_filter.mp hPmin).2
  have hQdeg := (Finset.mem_filter.mp hQmin).2
  have hRge := minPrimeDegree_le_of_mem hF0 (mem_primeSupport.mp hRcomp)
  have hRne : R.natDegree ≠ minPrimeDegree F := by
    intro heq
    exact hRnotM (Finset.mem_filter.mpr ⟨hRcomp, heq⟩)
  exact ⟨P, Q, R, hPQ, hPR, hQR, hsupport, hPmin, hQmin, hRcomp,
    hPdeg, hQdeg, by omega⟩

end

end FormalDerivativeSylvester
