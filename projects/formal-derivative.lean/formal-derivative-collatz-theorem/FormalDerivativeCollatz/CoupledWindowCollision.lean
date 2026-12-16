import FormalDerivativeCollatz.CoupledWindowPair

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

variable {x a : ℕ → ℕ} {b : ℕ}

/-- The first row is fixed before the lag varies. Once the lag is
    large, every reverse crossing on it lies between two forward ones. -/
theorem window_late_bracket (h : ∀ j, 2^a j*x (j+1) = 3*x j+1)
    (ho : ∀ j, Odd (x j)) (hi : Injective x) (b : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∀ i, dyadLoss (x i) (x (i+d)) = 1 →
      (∃ j, b ≤ j ∧ j < i ∧ dyadLoss (x (j+d)) (x j) = 1) ∧
      (∃ j, i < j ∧ dyadLoss (x (j+d)) (x j) = 1) := by
  have hp (r : ℕ) : 0 < x r := by have := Nat.odd_iff.mp (ho r); omega
  have hs := lag_error_summable h ho hi
  have he : 0 < lagTail x b :=
    (lag_tail_nonneg hp hs (b+1)).trans_lt (lag_tail_decreases hp (Nat.lt_succ_self b))
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((lag_tail_zero hs).eventually (gt_mem_nhds (half_pos he)))
  filter_upwards [lag_reverse_late hp hi (b+N),eventually_ge_atTop N,eventually_gt_atTop 0]
    with d ht hd hd'
  intro i hloss
  obtain ⟨k,hl,hu⟩ := (lag_up_iff h hp i d).mp hloss
  have hni := ht i hloss
  refine window_bracket h ho hi hd' (by omega) ?_ hl hu
  rw [lag_tail_level] at hu ⊢
  linarith only [hu,hN (i+1) (by omega),hN (b+d) (by omega),lag_tail_nonneg hp hs (i+1+d)]

/-- Existence of a reverse loss is eventually equivalent to the same
    lag occurring in two distinct forward rows of any sufficiently late tail. -/
theorem window_collision_iff (h : ∀ j, 2^a j*x (j+1) = 3*x j+1)
    (ho : ∀ j, Odd (x j)) (hi : Injective x) (hb : lagTail x b < 1) :
    ∀ᶠ d : ℕ in atTop, ReverseLag x d ↔
      ∃ i j, b ≤ i ∧ i < j ∧ dyadLoss (x (i+d)) (x i) = 1 ∧
        dyadLoss (x (j+d)) (x j) = 1 := by
  filter_upwards [window_late_bracket h ho hi b,eventually_gt_atTop 0] with d hh hd
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨⟨i,hi',hit,hu⟩,⟨j,htj,hv⟩⟩ := hh t ht
    exact ⟨i,j,hi',hit.trans htj,hu,hv⟩
  rintro ⟨i,j,hbi,hij,hu,hv⟩
  obtain ⟨t,_,_,ht⟩ := window_between h ho hi hb hd hbi hij hu hv
  exact ⟨t,ht⟩

end FormalDerivativeCollatz.Coupling
