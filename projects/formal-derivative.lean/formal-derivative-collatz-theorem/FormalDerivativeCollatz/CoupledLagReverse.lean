import FormalDerivativeCollatz.CoupledLagMesh

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- The larger input occurs first. The witness may depend on the lag. -/
def ReverseLag (x : ℕ → ℕ) (d : ℕ) : Prop :=
  ∃ i, dyadLoss (x i) (x (i+d)) = 1

variable {x a : ℕ → ℕ}

/-- On an escaping orbit, the earlier endpoint of a reversed match
    must eventually leave every fixed initial segment. -/
theorem lag_reverse_late (hp : ∀ i, 0 < x i) (hi : Injective x) (b : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∀ i, dyadLoss (x i) (x (i+d)) = 1 → b ≤ i := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (hi.nat_tendsto_atTop.eventually (eventually_gt_atTop ((range b).sup x)))
  filter_upwards [eventually_ge_atTop N] with d hd
  intro i hh
  by_contra! hl
  obtain ⟨k,_,hk,_⟩ := (lag_loss_nat (hp (i+d))).mp hh
  have hu : x i ≤ (range b).sup x := le_sup (f := x) (mem_range.mpr hl)
  have hm : x (i+d) ≤ 2^k*x (i+d) := Nat.le_mul_of_pos_left _ (by positivity)
  have ht : (range b).sup x < x (i+d) := hN _ (by omega)
  omega

/-- For every late reverse lag d, d log₂ 3 approaches an integer
    from below. This is uniform over all pairs realizing that lag. -/
theorem lag_reverse_resonance (h : ∀ i, 2^a i*x (i+1) = 3*x i+1)
    (ho : ∀ i, Odd (x i)) (hi : Injective x) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ReverseLag x d →
      ∃ k : ℤ, 0 < k - d*binaryAngle ∧ k - d*binaryAngle < ε := by
  have hp (j : ℕ) : 0 < x j := by have := Nat.odd_iff.mp (ho j); omega
  have hs := lag_error_summable h ho hi
  obtain ⟨b,hb⟩ := eventually_atTop.mp ((lag_tail_zero hs).eventually (gt_mem_nhds he))
  filter_upwards [lag_reverse_late hp hi b] with d hd
  rintro ⟨i,hl⟩
  obtain ⟨k,hk,hk'⟩ := (lag_up_iff h hp i d).mp hl
  have ht : lagTail x (i+1) < ε := hb _ (Nat.le_succ_of_le (hd i hl))
  rw [lag_tail_level] at hk hk'
  refine ⟨k,?_⟩
  constructor
  · linarith only [hk,(lag_tail_decreases hp).antitone (Nat.le_add_right i d)]
  linarith only [hk',ht,lag_tail_nonneg hp hs (i+1+d)]

end FormalDerivativeCollatz.Coupling
