import FormalDerivativeCollatz.QuietBand

/-! Transfer local agreement to an initial segment of the actual integer map. -/

namespace FormalDerivativeCollatz

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {P : ℕ → Prop} {M : ℕ}

theorem QuietBand.unit_bit (h : QuietBand P M) (hP : OrbitInvariant P) (hm : 2 ≤ M)
    {y : ℕ} (hy : y%3 ≠ 0) (hu : y < 6*M) : orbitBit P y = oddBit P M := by
  by_cases hl : 3*M ≤ y
  · have hc := h.flat hP hm (n := y/3) (by omega) (by omega)
    rw [hP.odd_bit] at hc
    rcases (show y = 3*(y/3)+1 ∨ y = 3*(y/3)+2 by omega) with he|he
    · have heq := h (y/3) (by omega) (by omega)
      rw [pairJump,← he,sub_eq_zero] at heq
      exact heq.trans hc
    · exact (congrArg (orbitBit P) he).trans hc
  · rw [← hP.double_bit y]
    exact h.unit_bit hP hm (y := 2*y) (by omega) (by omega)
termination_by 6*M-y
decreasing_by omega

theorem QuietBand.initial_segment (h : QuietBand P M) (hP : OrbitInvariant P) (hm : 2 ≤ M)
    {n : ℕ} (hn : 0 < n) (hu : n < 2*M) : P n ↔ P 1 := by
  obtain ⟨r,u,⟨k,rfl⟩,he⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have hk : 2*k+1 ≤ n := by
    rw [he]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hi := hP.iterates (2^r*(2*k+1)) r
  rw [ordinary_even_run] at hi
  rw [he,← hi,← orbitBit_eq_iff]
  change oddBit P k = orbitBit P 1
  rw [hP.odd_bit,h.unit_bit hP hm (y := 3*k+2) (by omega) (by omega),
    h.unit_bit hP hm (y := 1) (by decide) (by omega)]

theorem quiet_window_implies_hits {X : ℕ} (hx : 0 < X)
    (h : ∀ k, X ≤ k → k < 48*X → pairJump MissesOne k = 0)
    {n : ℕ} (hn : 0 < n) (hu : n < 4*X) : HitsOne n := by
  have hb : QuietBand MissesOne (2*X) := fun k hl hu => h k (by omega) (by omega)
  by_contra hm
  exact (hb.initial_segment missesOne_invariant (by omega) hn (by omega)).mp hm ⟨0,rfl⟩

theorem integerCollatz_iff_quiet_windows :
    IntegerCollatz ↔ ∀ B : ℕ, ∃ X > B, ∀ k, X ≤ k → k < 48*X → pairJump MissesOne k = 0 := by
  constructor
  · intro hc B
    exact ⟨B+1,by omega,fun k _ _ => integerCollatz_iff_zero_pair_jumps.mp hc k⟩
  · intro h n hn
    obtain ⟨X,hx,hw⟩ := h n
    exact quiet_window_implies_hits (by omega) hw hn (by omega)

end FormalDerivativeCollatz
