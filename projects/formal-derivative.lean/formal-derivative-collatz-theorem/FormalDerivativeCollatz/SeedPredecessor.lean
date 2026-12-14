import FormalDerivativeCollatz.SeedMinimum

/-! At a least seed, neither legal block can be prepended. The
obstruction holds at every finite depth, without a common infinite path. -/

namespace FormalDerivativeCollatz

set_option autoImplicit false
set_option maxHeartbeats 800000

private def seedSegment (m k : ℕ) : Prop :=
  ∀ j < k, 9*seedPath m j ≤ 8*seedPath m (j+1) ∧
    (j+1 < k → pairBit (seedPath m) j + pairBit (seedPath m) (j+1) ≤ 1)

private theorem prepend_digit {m v k b : ℕ} (h : seedSegment m k)
    (he : 9*v+b = 8*m) (hb : b ≤ 1)
    (ha : b+pairBit (seedPath m) 0 ≤ 1) :
    seedSegment v (k+1) ∧ pairBit (seedPath v) 0 = b := by
  have ht : seedStep v = m := by unfold seedStep; omega
  have hx (i : ℕ) : seedPath v (i+1) = seedPath m i := by rw [seedPath_tail,ht]
  have hd (i : ℕ) : pairBit (seedPath v) (i+1) = pairBit (seedPath m) i := by
    rw [pairBit,pairBit,hx,hx]
  have h0 : pairBit (seedPath v) 0 = b := by
    change 8*seedStep v-9*v = b
    rw [ht]
    omega
  refine ⟨?_,h0⟩
  rintro (_|j) hj
  · constructor
    · change 9*v ≤ 8*seedStep v
      rw [ht]
      omega
    · intro _
      rw [h0,hd 0]
      exact ha
  · obtain ⟨hl,hu⟩ := h j (by omega)
    rw [hx,hx,hd,hd]
    exact ⟨hl,fun hh => hu (by omega)⟩

theorem SeedPrefix.prepend_short {m d k : ℕ} (h : SeedPrefix m k) (he : m = 9*d) :
    SeedPrefix (8*d) (k+1) := by
  have hp := h.1
  have hd := h.2.1
  have hb : pairBit (seedPath m) 0 = 0 := by
    change 8*seedStep m-9*m = 0
    unfold seedStep
    omega
  exact ⟨by omega,by omega,(prepend_digit (m := m) (v := 8*d) (b := 0)
    (k := k) h.2.2 (by omega) (by decide) (by omega)).1⟩

theorem SeedPrefix.prepend_long {m d k : ℕ} (h : SeedPrefix m k) (he : 8*m = 81*d+1) :
    SeedPrefix (8*d) (k+2) := by
  have hd := h.2.1
  have hb : pairBit (seedPath m) 0 = 0 := by
    change 8*seedStep m-9*m = 0
    unfold seedStep
    omega
  obtain ⟨h1,he1⟩ := prepend_digit (m := m) (v := 9*d) (b := 1)
    (k := k) h.2.2 (by omega) (by decide) (by omega)
  exact ⟨by omega,by omega,(prepend_digit (v := 8*d) (b := 0) h1
    (by omega) (by decide) (by omega)).1⟩

theorem minSeed_no_predecessor (k : ℕ) :
    ¬ 9 ∣ minSeed k ∧ 8*minSeed k % 81 ≠ 1 := by
  have h := minSeed_spec k
  have hp := h.1
  constructor
  · rintro ⟨d,hd⟩
    have := minSeed_le ((h.prepend_short hd).shorten (Nat.le_succ k))
    omega
  · intro he
    have hd : 8*minSeed k = 81*(8*minSeed k/81)+1 := by omega
    have := minSeed_le ((h.prepend_long hd).shorten (by omega : k ≤ k+2))
    omega

end FormalDerivativeCollatz
