import FormalDerivativeCollatz.SeedOrder
import FormalDerivativeCollatz.SeedPredecessor

/-! The two predecessor congruences are exhaustive. Any meeting
with a least seed path has to start on that path. -/

namespace FormalDerivativeCollatz

set_option autoImplicit false
set_option maxHeartbeats 850000

def SeedRoot (m : ℕ) : Prop := ¬ 9 ∣ m ∧ 8*m % 81 ≠ 1

variable {v m k i j : ℕ}

theorem SeedPrefix.digit (h : SeedPrefix v k) (hi : i < k) :
    8*seedPath v (i+1) = 9*seedPath v i + pairBit (seedPath v) i ∧
    pairBit (seedPath v) i ≤ 1 := by
  have hl := (h.2.2 i hi).1
  have hu : 8*seedPath v (i+1) ≤ 9*seedPath v i+1 := by
    rw [seedPath_step]
    omega
  unfold pairBit
  omega

theorem SeedPrefix.has_ancestor (h : SeedPrefix v k) (hi : 0 < i) (hk : i ≤ k) :
    ¬ SeedRoot (seedPath v i) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨he,hb⟩ := h.digit hk
  change ¬ SeedRoot (seedPath v (j+1))
  rintro ⟨hs,hl⟩
  have h1 : pairBit (seedPath v) j = 1 := by omega
  cases j with
  | zero =>
    have hd := h.2.1
    change 8*seedPath v 1 = 9*v+pairBit (seedPath v) 0 at he
    omega
  | succ j =>
    have ha := (h.2.2 j (by omega)).2 hk
    have hp := (h.digit (show j < k by omega)).1
    omega

theorem SeedRoot.meeting (hm : SeedRoot m) (hv : SeedPrefix v j)
    (he : seedPath m i = seedPath v j) :
    j ≤ i ∧ v = seedPath m (i-j) := by
  rcases le_or_gt j i with hj|hj
  · exact ⟨hj,(seedPath_aligned he.symm hj).symm⟩
  have hh := hv.has_ancestor (show 0 < j-i by omega) (by omega)
  rw [seedPath_aligned he hj.le] at hh
  exact (hh hm).elim

theorem minSeed_meeting (hv : SeedPrefix v j)
    (he : seedPath (minSeed k) i = seedPath v j) :
    j ≤ i ∧ v = seedPath (minSeed k) (i-j) ∧ minSeed k ≤ v := by
  obtain ⟨hj,hx⟩ := SeedRoot.meeting (minSeed_no_predecessor k) hv he
  have hp := (minSeed_spec k).1
  have hd := (minSeed_spec k).2.1
  refine ⟨hj,hx,?_⟩
  rw [hx]
  exact (seedPath_increasing (m := minSeed k) (by omega)).monotone (Nat.zero_le (i-j))

theorem seedRoots_disjoint (hm : SeedRoot m) (hv : SeedRoot v)
    (ha : SeedPrefix m i) (hb : SeedPrefix v j) (hne : m ≠ v) :
    seedPath m i ≠ seedPath v j := by
  intro he
  obtain ⟨hj,hx⟩ := hm.meeting hb he
  have hi := (hv.meeting ha he.symm).1
  rw [show i-j = 0 by omega] at hx
  exact hne hx.symm

end FormalDerivativeCollatz
