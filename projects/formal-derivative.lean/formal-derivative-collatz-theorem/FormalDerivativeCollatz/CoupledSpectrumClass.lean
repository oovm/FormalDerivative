import FormalDerivativeCollatz.CoupledSpectrumThreshold

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Two starts are in the same class when they meet, with independent
clocks. Zero is allowed here and forms a separate class. -/
def CoHit (x y : ℕ) : Prop := ∃ i j : ℕ, shortcut^[i] x = shortcut^[j] y

theorem CoHit.refl (x : ℕ) : CoHit x x := ⟨0, 0, rfl⟩

theorem CoHit.symm {x y : ℕ} (h : CoHit x y) : CoHit y x := by
  obtain ⟨i, j, h⟩ := h
  exact ⟨j, i, h.symm⟩

theorem CoHit.trans {x y z : ℕ} (h : CoHit x y) (g : CoHit y z) : CoHit x z := by
  obtain ⟨i, j, he⟩ := h
  obtain ⟨a, b, hg⟩ := g
  exact ⟨i+a, b+j, (gain_meet_comp he hg).1⟩

noncomputable def classRoot (x : ℕ) : ℕ := sInf {y : ℕ | CoHit x y}

theorem classRoot_mem (x : ℕ) : CoHit x (classRoot x) :=
  Nat.sInf_mem (s := {y : ℕ | CoHit x y}) ⟨x, CoHit.refl x⟩

theorem CoHit.root_eq {x y : ℕ} (h : CoHit x y) : classRoot x = classRoot y := by
  have hh : {z : ℕ | CoHit x z} = {z : ℕ | CoHit y z} := by
    ext z
    exact ⟨fun g => h.symm.trans g, fun g => h.trans g⟩
  unfold classRoot
  rw [hh]

/-- Every orbit has a terminal part on which the map is injective.
For a repeating orbit take a cycle point, otherwise take the start. -/
theorem tail_spine_exists (x : ℕ) :
    ∃ y : ℕ, CoHit x y ∧ ForwardSpine (Set.range (fun i : ℕ => shortcut^[i] y)) := by
  by_cases hi : Injective (fun t : ℕ => shortcut^[t] x)
  · exact ⟨x, CoHit.refl x, escape_spine hi⟩
  unfold Injective at hi
  push Not at hi
  obtain ⟨i, j, he, hn⟩ := hi
  obtain ⟨a, b, hab, hh⟩ : ∃ a b : ℕ, a < b ∧ shortcut^[b] x = shortcut^[a] x := by
    rcases hn.lt_or_gt with h|h
    · exact ⟨i, j, h, he.symm⟩
    exact ⟨j, i, h, he⟩
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hab.le
  rw [add_comm, iterate_add_apply] at hh
  have hp : IsPeriodicPt shortcut p (shortcut^[a] x) := hh
  refine ⟨shortcut^[a] x, ⟨a, 0, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨i+1, iterate_succ_apply' _ _ _⟩
  · apply cycle_spine.inj.mono
    rintro _ ⟨i, rfl⟩
    exact ⟨p, by omega, hp.apply_iterate i⟩

end FormalDerivativeCollatz.Coupling
