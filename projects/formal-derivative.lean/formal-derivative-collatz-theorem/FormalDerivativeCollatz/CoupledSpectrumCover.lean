import FormalDerivativeCollatz.CoupledSpectrumClass

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Select a single injective tail in each class. The selection does
not assume that the class is periodic or reaches a specified value. -/
theorem covering_spine :
    ∃ S : Set ℕ, ForwardSpine S ∧ ∀ x : ℕ, ∃ i : ℕ, shortcut^[i] x ∈ S := by
  choose y hy hs using tail_spine_exists
  let R := fun r => Set.range (fun i : ℕ => shortcut^[i] (y r))
  let S := {v : ℕ | ∃ x : ℕ, v ∈ R (classRoot x)}
  have hc (x u : ℕ) (hu : u ∈ R (classRoot x)) : CoHit x u := by
    obtain ⟨i, rfl⟩ := hu
    exact ((classRoot_mem x).trans (hy _)).trans ⟨i, 0, rfl⟩
  refine ⟨S, ⟨?_, ?_⟩, ?_⟩
  · rintro u ⟨x, hu⟩
    exact ⟨x, (hs _).step hu⟩
  · rintro u ⟨x, hu⟩ v ⟨w, hv⟩ he
    have huv : CoHit u v := ⟨1, 1, he⟩
    have hr := (((hc x u hu).trans huv).trans (hc w v hv).symm).root_eq
    rw [hr] at hu
    exact (hs _).inj hu hv he
  · intro x
    obtain ⟨i, j, he⟩ := (classRoot_mem x).trans (hy _)
    exact ⟨i, x, j, he.symm⟩

/-- All sources have well-defined first entry clocks on one common
spine, even if there are infinitely many escaping classes. -/
theorem all_first_entries :
    ∃ (S : Set ℕ) (a z : ℕ → ℕ), ForwardSpine S ∧ ∀ i, FirstEntry S i (a i) (z i) := by
  classical
  obtain ⟨S, hs, hh⟩ := covering_spine
  let a := fun i => Nat.find (hh i)
  exact ⟨S, a, fun i => shortcut^[a i] i, hs, fun i =>
    ⟨Nat.find_spec (hh i), rfl, fun _ hj => Nat.find_min (hh i) hj⟩⟩

theorem universal_rank_criterion :
    ∃ (S : Set ℕ) (a z : ℕ → ℕ), ForwardSpine S ∧ (∀ i, FirstEntry S i (a i) (z i)) ∧
      ∀ h : ℕ → ℝ, (∀ i, 0 ≤ h i) → Antitone h →
        (Summable (rankTerm S a z h) ↔ Summable (fun r : ℕ => h (2^r))) := by
  obtain ⟨S, a, z, hs, he⟩ := all_first_entries
  exact ⟨S, a, z, hs, he, fun _ hn hm => all_rank_iff hs (fun i _ => he i) hn hm⟩

end FormalDerivativeCollatz.Coupling
