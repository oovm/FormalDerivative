import FormalDerivativeCollatz.CoupledMergeFiber

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped Classical

/-- A maximal family with disjoint sets of observations covers the original family
    by its conflict neighborhoods. -/
theorem pack_reads {ι : Type} (S : Finset ℕ) (I : Finset ι) (f : ι → ℕ → ℕ)
    (hI : I.Nonempty) (D : ℕ)
    (hD : ∀ i ∈ I, ∀ y, (S.filter fun x => f i x = y).card ≤ D) :
    ∃ A ⊆ S, S.card ≤ A.card * (I.card * (I.card * D)) ∧
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∀ i ∈ I, ∀ j ∈ I, f i x ≠ f j y := by
  let good := fun A : Finset ℕ =>
    ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∀ i ∈ I, ∀ j ∈ I, f i x ≠ f j y
  let C := S.powerset.filter good
  have hc : C.Nonempty := ⟨∅,by simp [C,good]⟩
  obtain ⟨A,hA,hmax⟩ := exists_max_image C card hc
  obtain ⟨hs,hg⟩ := mem_filter.mp hA
  have has := mem_powerset.mp hs
  let F := fun x i j => S.filter (fun y => f j y = f i x)
  let clash := fun x => I.biUnion (fun i => I.biUnion (F x i))
  have cov : S ⊆ A.biUnion clash := by
    intro y hy
    by_contra hn
    have hsep (x : ℕ) (hx : x ∈ A) (i : ι) (hi : i ∈ I) (j : ι) (hj : j ∈ I) :
        f i x ≠ f j y := by
      intro e
      exact hn (mem_biUnion.mpr ⟨x,hx,mem_biUnion.mpr ⟨i,hi,
        mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hy,e.symm⟩⟩⟩⟩)
    obtain ⟨i,hi⟩ := hI
    have hya : y ∉ A := fun h => hsep y h i hi i hi rfl
    have hnew : good (insert y A) := by
      intro x hx z hz hne i hi j hj
      rcases mem_insert.mp hx with rfl|hxa <;> rcases mem_insert.mp hz with rfl|hza
      · exact (hne rfl).elim
      · exact (hsep z hza j hj i hi).symm
      · exact hsep x hxa i hi j hj
      · exact hg x hxa z hza hne i hi j hj
    have hb := hmax (insert y A) (mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset hy has),hnew⟩)
    rw [card_insert_of_notMem hya] at hb
    omega
  refine ⟨A,has,(card_le_card cov).trans ?_,hg⟩
  apply card_biUnion_le_card_mul
  intro x _
  apply card_biUnion_le_card_mul
  intro i _
  apply card_biUnion_le_card_mul
  intro j hj
  exact hD j hj (f i x)

end FormalDerivativeCollatz.Coupling
