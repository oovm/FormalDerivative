import FormalDerivativeCollatz.MixedPairCriterion

/-! The rounded update is total. A failed division is recorded by
the lower inequality; rounding alone never certifies a prefix. -/

namespace FormalDerivativeCollatz

set_option autoImplicit false
set_option maxHeartbeats 800000

def seedStep (v : ℕ) : ℕ := (9*v+1)/8

def seedPath (m j : ℕ) : ℕ := seedStep^[j] m

def SeedPrefix (m k : ℕ) : Prop :=
  0 < m ∧ 8 ∣ m ∧ ∀ j < k,
    9*seedPath m j ≤ 8*seedPath m (j+1) ∧
    (j+1 < k → pairBit (seedPath m) j + pairBit (seedPath m) (j+1) ≤ 1)

theorem seedPath_step (m j : ℕ) :
    seedPath m (j+1) = (9*seedPath m j+1)/8 := by
  rw [seedPath,Function.iterate_succ_apply']; rfl

theorem seedPath_tail (m j : ℕ) : seedPath m (j+1) = seedPath (seedStep m) j :=
  Function.iterate_succ_apply seedStep j m

theorem PairSteps.seedPath {u : ℕ → ℕ} (h : PairSteps u) :
    FormalDerivativeCollatz.seedPath (u 0) = u := by
  funext j
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [seedPath_step,ih]
    have := h j
    omega

theorem SeedPrefix.shorten {m k l : ℕ} (h : SeedPrefix m k) (hl : l ≤ k) : SeedPrefix m l :=
  ⟨h.1,h.2.1,fun j hj => ⟨(h.2.2 j (by omega)).1,
    fun ht => (h.2.2 j (by omega)).2 (by omega)⟩⟩

theorem seed_all_iff (m : ℕ) : (∀ k, SeedPrefix m k) ↔
    0 < m ∧ DualPair (seedPath m) ∧ pairBit (seedPath m) 0 = 0 := by
  constructor
  · intro h
    have hp : PairSteps (seedPath m) := by
      intro j
      refine ⟨((h (j+1)).2.2 j (by omega)).1,?_⟩
      rw [seedPath_step]
      omega
    refine ⟨(h 0).1,hp.dual_iff.mpr (fun j => ((h (j+2)).2.2 j (by omega)).2 (by omega)),?_⟩
    have he := (hp.bit 0).1
    have hb := (h 0).2.1
    have hc := (hp.bit 0).2
    change 8*seedPath m 1 = 9*m+pairBit (seedPath m) 0 at he
    omega
  · rintro ⟨hm,hu,hb⟩ k
    have he := (hu.1.bit 0).1
    change 8*seedPath m 1 = 9*m+pairBit (seedPath m) 0 at he
    refine ⟨hm,by omega,fun j _ => ⟨(hu.1 j).1,fun _ => ?_⟩⟩
    exact hu.1.dual_iff.mp hu j

theorem mixed_entry_iff_seed (y : ℕ) :
    MixedEntry y ↔ ∃ m, y+7 = 3*m ∧ ∀ k, SeedPrefix m k := by
  rw [mixed_entry_iff]
  constructor
  · rintro ⟨u,hu,hb,he⟩
    refine ⟨u 0,he,(seed_all_iff _).mpr ⟨by omega,?_,?_⟩⟩
    · rw [hu.1.seedPath]; exact hu
    · rw [hu.1.seedPath]; exact hb
  · rintro ⟨m,he,h⟩
    obtain ⟨_,hu,hb⟩ := (seed_all_iff m).mp h
    exact ⟨seedPath m,hu,hb,he⟩

end FormalDerivativeCollatz
