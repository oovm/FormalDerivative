import FormalDerivativeCollatz.CoupledSpectrumCriterion

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Count the strictly smaller positive sources that first enter at the
same point, with the same elapsed time and odd count. -/
noncomputable def earlierSources (S : Set ℕ) (v a z : ℕ) : Finset ℕ := by
  classical
  exact (range v).filter (fun u => 0 < u ∧ FirstEntry S u a z ∧ oddSteps a u = oddSteps a v)

theorem earlierSources_mem {S : Set ℕ} {u v a z : ℕ} :
    u ∈ earlierSources S v a z ↔
      u < v ∧ 0 < u ∧ FirstEntry S u a z ∧ oddSteps a u = oddSteps a v := by
  classical
  simp only [earlierSources, mem_filter, mem_range]

theorem earlierSources_lt {S : Set ℕ} {u v a z : ℕ} (hu : 0 < u) (hl : u < v)
    (he : FirstEntry S u a z) (ho : oddSteps a u = oddSteps a v) :
    (earlierSources S u a z).card < (earlierSources S v a z).card := by
  apply card_lt_card
  constructor
  · intro i hi
    obtain ⟨hi, hp, ha, hn⟩ := earlierSources_mem.mp hi
    exact earlierSources_mem.mpr ⟨hi.trans hl, hp, ha, hn.trans ho⟩
  · intro hh
    exact (lt_irrefl u) (earlierSources_mem.mp
      (hh (earlierSources_mem.mpr ⟨hl, hu, he, ho⟩))).1

/-- The rank within a single triple is an injective label, so fixing it
allows the spectrum count to be used without choosing representatives. -/
theorem fixed_rank_distinct {A : Finset ℕ} {S : Set ℕ} {a z : ℕ → ℕ}
    (he : ∀ i ∈ A, FirstEntry S i (a i) (z i)) (hp : ∀ i ∈ A, 0 < i)
    {k : ℕ} (hk : ∀ i ∈ A, (earlierSources S i (a i) (z i)).card = k) :
    DistinctEntries A id a z := by
  intro i hi j hj h
  simp only [Prod.mk.injEq, id_eq] at h
  obtain ⟨hz, ha, ho⟩ := h
  have hr := (hk i hi).trans (hk j hj).symm
  have hei := he i hi
  rw [ha, hz] at hr hei
  rw [ha] at ho
  rcases lt_trichotomy i j with hl|hl|hl
  · exact ((earlierSources_lt (hp i hi) hl hei ho).ne hr).elim
  · exact hl
  exact ((earlierSources_lt (hp j hj) hl (he j hj) ho.symm).ne hr.symm).elim

end FormalDerivativeCollatz.Coupling
