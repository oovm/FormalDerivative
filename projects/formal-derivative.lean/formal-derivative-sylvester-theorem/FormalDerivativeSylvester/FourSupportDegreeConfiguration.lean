import FormalDerivativeSylvester.FourPrimeSupport

/-!
# 四支撑的最小次数分类

若最小次数素因子集合 `M` 的基数为偶数，则它只能有两个或四个点。
`M.card=4` 时四个支撑点同度；`M.card=2` 时可记其两点为 `P,Q`，
另外两点 `R,S` 的次数都严格大于 `deg P=deg Q`。
本文件只给出存在性命题，不对 `R,S` 的大小顺序作选择。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

/-- 四支撑在偶基数最小次数集合下的分类。 -/
theorem four_support_degree_configuration
    {F : F2Poly} (hF0 : F ≠ 0) (hPerfect : OddPerfectPolynomial F hF0)
    (hcard : (primeSupport F).card = 4)
    (heven : Even (minimalDegreePrimes F).card) :
    (∀ X ∈ primeSupport F, X.natDegree = minPrimeDegree F) ∨
      ∃ P Q R S : F2Poly,
        P ≠ Q ∧ P ≠ R ∧ P ≠ S ∧ Q ≠ R ∧ Q ≠ S ∧ R ≠ S ∧
        primeSupport F = {P, Q, R, S} ∧
        P ∈ minimalDegreePrimes F ∧ Q ∈ minimalDegreePrimes F ∧
        R ∈ primeSupport F ∧ S ∈ primeSupport F ∧
        P.natDegree = minPrimeDegree F ∧ Q.natDegree = minPrimeDegree F ∧
        P.natDegree < R.natDegree ∧ P.natDegree < S.natDegree := by
  let M := minimalDegreePrimes F
  have hMsub : M ⊆ primeSupport F := Finset.filter_subset _ _
  have hMcardle : M.card ≤ 4 := by
    rw [← hcard]
    exact Finset.card_le_card hMsub
  have hMnonempty : M.Nonempty :=
    minimalDegreePrimes_nonempty hF0 hPerfect.monic hPerfect.nonconstant
  have hMpos : 0 < M.card := Finset.card_pos.mpr hMnonempty
  have hMeven : Even M.card := by simpa [M] using heven
  obtain ⟨k, hk⟩ := hMeven
  have hM2or4 : M.card = 2 ∨ M.card = 4 := by omega
  rcases hM2or4 with hM2 | hM4
  · rcases Finset.card_eq_two.mp hM2 with ⟨P, Q, hPQ, hMeq⟩
    have hPmin : P ∈ M := by rw [hMeq]; simp
    have hQmin : Q ∈ M := by rw [hMeq]; simp
    have hPcomp := hMsub hPmin
    have hQcomp := hMsub hQmin
    let U := primeSupport F \ M
    have hUcard : U.card = 2 := by
      have hcardUnion : (M ∪ U).card = 4 := by
        rw [Finset.union_sdiff_of_subset hMsub, hcard]
      have hdisj : Disjoint M U := Finset.disjoint_sdiff
      rw [Finset.card_union_of_disjoint hdisj, hM2] at hcardUnion
      omega
    rcases Finset.card_eq_two.mp hUcard with ⟨R, S, hRS, hUeq⟩
    have hRU : R ∈ U := by rw [hUeq]; simp
    have hSU : S ∈ U := by rw [hUeq]; simp
    have hRcomp : R ∈ primeSupport F := (Finset.mem_sdiff.mp hRU).1
    have hScomp : S ∈ primeSupport F := (Finset.mem_sdiff.mp hSU).1
    have hRnotM : R ∉ M := (Finset.mem_sdiff.mp hRU).2
    have hSnotM : S ∉ M := (Finset.mem_sdiff.mp hSU).2
    have hsupport : primeSupport F = {P, Q, R, S} := by
      calc
        primeSupport F = M ∪ U := (Finset.union_sdiff_of_subset hMsub).symm
        _ = {P, Q} ∪ {R, S} := by rw [show M = {P, Q} from hMeq, show U = {R, S} from hUeq]
        _ = {P, Q, R, S} := by ext X; simp only [Finset.mem_union,
          Finset.mem_insert, Finset.mem_singleton]; tauto
    have hPR : P ≠ R := by
      intro h; subst R; exact hRnotM hPmin
    have hPS : P ≠ S := by
      intro h; subst S; exact hSnotM hPmin
    have hQR : Q ≠ R := by
      intro h; subst R; exact hRnotM hQmin
    have hQS : Q ≠ S := by
      intro h; subst S; exact hSnotM hQmin
    have hPdeg := (Finset.mem_filter.mp hPmin).2
    have hQdeg := (Finset.mem_filter.mp hQmin).2
    have hRge := minPrimeDegree_le_of_mem hF0 (mem_primeSupport.mp hRcomp)
    have hSge := minPrimeDegree_le_of_mem hF0 (mem_primeSupport.mp hScomp)
    have hRne : R.natDegree ≠ minPrimeDegree F := by
      intro heq
      exact hRnotM (Finset.mem_filter.mpr ⟨hRcomp, heq⟩)
    have hSne : S.natDegree ≠ minPrimeDegree F := by
      intro heq
      exact hSnotM (Finset.mem_filter.mpr ⟨hScomp, heq⟩)
    exact Or.inr ⟨P, Q, R, S, hPQ, hPR, hPS, hQR, hQS, hRS, hsupport,
      hPmin, hQmin, hRcomp, hScomp, hPdeg, hQdeg, by omega, by omega⟩
  · left
    have hMeq : M = primeSupport F :=
      Finset.eq_of_subset_of_card_le hMsub (by rw [hcard, hM4])
    intro X hX
    have hXmin : X ∈ M := by rw [hMeq]; exact hX
    exact (Finset.mem_filter.mp hXmin).2

end

end FormalDerivativeSylvester
