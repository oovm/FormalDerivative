import FormalDerivativeCollatz.HistorySection

/-! A high history peak must have a smaller or equal odd predecessor.
This constrains the value itself, even if a different history is used. -/

namespace FormalDerivativeCollatz

set_option autoImplicit false

theorem HistoryPeak.last_step {y : ℕ} (h : HistoryPeak y) (hy : 486 ≤ y) :
    ∃ u : ℕ, Odd u ∧ u < y ∧ 2*y = 3*u+1 := by
  rcases h with he|⟨p,hl,hu,hc⟩
  · omega
  have hp : 0 < p := by
    by_contra! hz
    rw [show p = 0 by omega] at hu
    norm_num at hu
    omega
  obtain ⟨x,a,hx,ho,he,hb⟩ := (capped_arrival_iff hl le_rfl).mp hc
  let j := 5*p-1
  have hj : j+1 = 5*p := by unfold j; omega
  have ht := hx j
  rw [hj,he] at ht
  have hjl := hb j (by omega)
  have ha : a j = 1 := by
    by_cases hz : a j = 0
    · rw [hz,pow_zero,one_mul] at ht
      have h1 := Nat.odd_iff.mp (ho j)
      have h2 := Nat.odd_iff.mp (ho (5*p))
      omega
    by_contra hne
    have h4 := Nat.mul_le_mul_right y
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ a j by omega))
    norm_num at h4
    omega
  rw [ha,pow_one] at ht
  exact ⟨x j,ho j,by omega,ht⟩

theorem HistoryPeak.high_residue {y : ℕ} (h : HistoryPeak y) (hy : 486 ≤ y) :
    y % 3 = 2 := by
  obtain ⟨u,_,_,he⟩ := h.last_step hy
  omega

theorem quarter_step_not_history {x y : ℕ} (h : 4*y = 3*x+1) (hy : 486 ≤ y) :
    ¬ HistoryPeak y := by
  intro hp
  have := hp.high_residue hy
  omega

end FormalDerivativeCollatz
