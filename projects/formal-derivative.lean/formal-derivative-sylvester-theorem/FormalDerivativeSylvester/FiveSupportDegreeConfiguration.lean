import FormalDerivativeSylvester.FivePrimeLowerBound

/-!
# 五支撑的最小度分类

五支撑时，最小度集合 `M` 的偶数基数只能是 `2` 或 `4`：

* `M.card=2`：两个同度最小点，其余三点次数严格更大；
* `M.card=4`：四个同度最小点，剩下一点严格更大。

本文件只给出无序的其余支撑点，不预先对三个较大点的次数排序。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

/-- 五支撑的两类最小度配置。 -/
theorem five_support_degree_configuration
    {F : F2Poly} (hF0 : F ≠ 0) (hPerfect : OddPerfectPolynomial F hF0)
    (hcard : (primeSupport F).card = 5) :
    (∃ P Q R S T : F2Poly,
      primeSupport F = {P, Q, R, S, T} ∧
      P ≠ Q ∧ P ≠ R ∧ P ≠ S ∧ P ≠ T ∧
      Q ≠ R ∧ Q ≠ S ∧ Q ≠ T ∧ R ≠ S ∧ R ≠ T ∧ S ≠ T ∧
      P ∈ minimalDegreePrimes F ∧ Q ∈ minimalDegreePrimes F ∧
      R ∈ primeSupport F ∧ S ∈ primeSupport F ∧ T ∈ primeSupport F ∧
      P.natDegree = minPrimeDegree F ∧ Q.natDegree = minPrimeDegree F ∧
      P.natDegree < R.natDegree ∧ P.natDegree < S.natDegree ∧
      P.natDegree < T.natDegree) ∨
    (∃ P Q R S T : F2Poly,
      primeSupport F = {P, Q, R, S, T} ∧
      P ≠ Q ∧ P ≠ R ∧ P ≠ S ∧ P ≠ T ∧
      Q ≠ R ∧ Q ≠ S ∧ Q ≠ T ∧ R ≠ S ∧ R ≠ T ∧ S ≠ T ∧
      P ∈ minimalDegreePrimes F ∧ Q ∈ minimalDegreePrimes F ∧
      R ∈ minimalDegreePrimes F ∧ S ∈ minimalDegreePrimes F ∧
      T ∈ primeSupport F ∧
      P.natDegree = minPrimeDegree F ∧ Q.natDegree = minPrimeDegree F ∧
      R.natDegree = minPrimeDegree F ∧ S.natDegree = minPrimeDegree F ∧
      P.natDegree < T.natDegree) := by
  let M := minimalDegreePrimes F
  have hMsub : M ⊆ primeSupport F := Finset.filter_subset _ _
  have hMcardle : M.card ≤ 5 := by
    rw [← hcard]
    exact Finset.card_le_card hMsub
  have hMnonempty : M.Nonempty :=
    minimalDegreePrimes_nonempty hF0 hPerfect.monic hPerfect.nonconstant
  have hMpos : 0 < M.card := Finset.card_pos.mpr hMnonempty
  have hMeven : Even M.card := even_card_minimalDegreePrimes hF0 hPerfect
  obtain ⟨k, hk⟩ := hMeven
  have hM2or4 : M.card = 2 ∨ M.card = 4 := by omega
  rcases hM2or4 with hM2 | hM4
  · obtain ⟨P, Q, hPQ, hMeq⟩ := Finset.card_eq_two.mp hM2
    have hPmin : P ∈ M := by rw [hMeq]; simp
    have hQmin : Q ∈ M := by rw [hMeq]; simp
    let U := primeSupport F \ M
    have hUcard : U.card = 3 := by
      have hcardUnion : (M ∪ U).card = 5 := by
        rw [Finset.union_sdiff_of_subset hMsub, hcard]
      have hdisj : Disjoint M U := Finset.disjoint_sdiff
      rw [Finset.card_union_of_disjoint hdisj, hM2] at hcardUnion
      omega
    obtain ⟨R, S, T, hRS, hRT, hST, hUeq⟩ := Finset.card_eq_three.mp hUcard
    have hRU : R ∈ U := by rw [hUeq]; simp
    have hSU : S ∈ U := by rw [hUeq]; simp
    have hTU : T ∈ U := by rw [hUeq]; simp
    have hRcomp := (Finset.mem_sdiff.mp hRU).1
    have hScomp := (Finset.mem_sdiff.mp hSU).1
    have hTcomp := (Finset.mem_sdiff.mp hTU).1
    have hRnotM := (Finset.mem_sdiff.mp hRU).2
    have hSnotM := (Finset.mem_sdiff.mp hSU).2
    have hTnotM := (Finset.mem_sdiff.mp hTU).2
    have hsupport : primeSupport F = {P, Q, R, S, T} := by
      calc
        primeSupport F = M ∪ U := (Finset.union_sdiff_of_subset hMsub).symm
        _ = {P, Q} ∪ {R, S, T} := by
          rw [show M = {P, Q} from hMeq, show U = {R, S, T} from hUeq]
        _ = {P, Q, R, S, T} := by ext X; simp only [Finset.mem_union,
          Finset.mem_insert, Finset.mem_singleton]; tauto
    have hPR : P ≠ R := by intro h; subst R; exact hRnotM hPmin
    have hPS : P ≠ S := by intro h; subst S; exact hSnotM hPmin
    have hPT : P ≠ T := by intro h; subst T; exact hTnotM hPmin
    have hQR : Q ≠ R := by intro h; subst R; exact hRnotM hQmin
    have hQS : Q ≠ S := by intro h; subst S; exact hSnotM hQmin
    have hQT : Q ≠ T := by intro h; subst T; exact hTnotM hQmin
    have hPdeg := (Finset.mem_filter.mp hPmin).2
    have hQdeg := (Finset.mem_filter.mp hQmin).2
    have hRge := minPrimeDegree_le_of_mem hF0 (mem_primeSupport.mp hRcomp)
    have hSge := minPrimeDegree_le_of_mem hF0 (mem_primeSupport.mp hScomp)
    have hTge := minPrimeDegree_le_of_mem hF0 (mem_primeSupport.mp hTcomp)
    have hRne : R.natDegree ≠ minPrimeDegree F := by
      intro heq; exact hRnotM (Finset.mem_filter.mpr ⟨hRcomp, heq⟩)
    have hSne : S.natDegree ≠ minPrimeDegree F := by
      intro heq; exact hSnotM (Finset.mem_filter.mpr ⟨hScomp, heq⟩)
    have hTne : T.natDegree ≠ minPrimeDegree F := by
      intro heq; exact hTnotM (Finset.mem_filter.mpr ⟨hTcomp, heq⟩)
    exact Or.inl ⟨P, Q, R, S, T, hsupport, hPQ, hPR, hPS, hPT,
      hQR, hQS, hQT, hRS, hRT, hST, hPmin, hQmin, hRcomp, hScomp, hTcomp,
      hPdeg, hQdeg, by omega, by omega, by omega⟩
  · obtain ⟨P, Q, R, S, hPQ, hPR, hPS, hQR, hQS, hRS, hMeq⟩ :=
      Finset.card_eq_four.mp hM4
    have hPmin : P ∈ M := by rw [hMeq]; simp
    have hQmin : Q ∈ M := by rw [hMeq]; simp
    have hRmin : R ∈ M := by rw [hMeq]; simp
    have hSmin : S ∈ M := by rw [hMeq]; simp
    let U := primeSupport F \ M
    have hUcard : U.card = 1 := by
      have hcardUnion : (M ∪ U).card = 5 := by
        rw [Finset.union_sdiff_of_subset hMsub, hcard]
      have hdisj : Disjoint M U := Finset.disjoint_sdiff
      rw [Finset.card_union_of_disjoint hdisj, hM4] at hcardUnion
      omega
    obtain ⟨T, hUeq⟩ := Finset.card_eq_one.mp hUcard
    have hTU : T ∈ U := by rw [hUeq]; simp
    have hTcomp := (Finset.mem_sdiff.mp hTU).1
    have hTnotM := (Finset.mem_sdiff.mp hTU).2
    have hsupport : primeSupport F = {P, Q, R, S, T} := by
      calc
        primeSupport F = M ∪ U := (Finset.union_sdiff_of_subset hMsub).symm
        _ = {P, Q, R, S} ∪ {T} := by
          rw [show M = {P, Q, R, S} from hMeq, show U = {T} from hUeq]
        _ = {P, Q, R, S, T} := by ext X; simp only [Finset.mem_union,
          Finset.mem_insert, Finset.mem_singleton]; tauto
    have hPT : P ≠ T := by intro h; subst T; exact hTnotM hPmin
    have hQT : Q ≠ T := by intro h; subst T; exact hTnotM hQmin
    have hRT : R ≠ T := by intro h; subst T; exact hTnotM hRmin
    have hST : S ≠ T := by intro h; subst T; exact hTnotM hSmin
    have hPdeg := (Finset.mem_filter.mp hPmin).2
    have hQdeg := (Finset.mem_filter.mp hQmin).2
    have hRdeg := (Finset.mem_filter.mp hRmin).2
    have hSdeg := (Finset.mem_filter.mp hSmin).2
    have hTge := minPrimeDegree_le_of_mem hF0 (mem_primeSupport.mp hTcomp)
    have hTne : T.natDegree ≠ minPrimeDegree F := by
      intro heq; exact hTnotM (Finset.mem_filter.mpr ⟨hTcomp, heq⟩)
    exact Or.inr ⟨P, Q, R, S, T, hsupport, hPQ, hPR, hPS, hPT,
      hQR, hQS, hQT, hRS, hRT, hST, hPmin, hQmin, hRmin, hSmin, hTcomp,
      hPdeg, hQdeg, hRdeg, hSdeg, by omega⟩

end

end FormalDerivativeSylvester
