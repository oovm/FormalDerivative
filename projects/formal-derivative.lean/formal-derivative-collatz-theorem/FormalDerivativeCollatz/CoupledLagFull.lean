import FormalDerivativeCollatz.CoupledLagPrefix

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

variable {x a : ℕ → ℕ}

/-- The entire prefix interval, not just its bottom third, gives
    one-sided resonance when the later odd input tends to infinity. -/
theorem lag_prefix_resonance (h : ∀ i, 2^a i*x (i+1) = 3*x i+1)
    (ho : ∀ i, Odd (x i)) (hi : Injective x) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, PrefixLag x d →
      ∃ k : ℤ, 0 < k - d*binaryAngle ∧ k - d*binaryAngle < ε := by
  have hp (j : ℕ) : 0 < x j := by have := Nat.odd_iff.mp (ho j); omega
  have hs := lag_error_summable h ho hi
  obtain ⟨b,hb⟩ := eventually_atTop.mp
    ((lag_tail_zero hs).eventually (gt_mem_nhds (half_pos he)))
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (hi.nat_tendsto_atTop.eventually (eventually_gt_atTop ((range b).sup x)))
  have ht := ((odd_reciprocal_summable h ho hi).tendsto_atTop_zero.const_mul 2)
  rw [mul_zero] at ht
  obtain ⟨M,hM⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (half_pos he)))
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop M,eventually_gt_atTop 0]
    with d hd hd' hd₀
  rintro ⟨i,k,hk,hv⟩
  have hbi : b ≤ i := by
    by_contra! hl
    have ha : x i ≤ (range b).sup x := le_sup (f := x) (mem_range.mpr hl)
    have ht' : (range b).sup x < x (i+d) := hN _ (by omega)
    have := lag_prefix_smaller (hp _) hk hv
    omega
  have hu : lagTail x i < ε/2 := hb i hbi
  have hw : 2/(x (i+d):ℝ) < ε/2 := by
    rw [div_eq_mul_inv]
    exact hM _ (by omega)
  obtain ⟨s,hs',_⟩ := lag_common_lift h hp i d
  rw [lag_tail_level] at hs'
  obtain ⟨hl,hr⟩ := lag_prefix_width (hp _) hv
  refine ⟨s-k,?_⟩
  push_cast
  constructor
  · linarith only [hs',hl,lag_tail_decreases hp (show i < i+d by omega)]
  linarith only [hs',hr,hu,hw,lag_tail_nonneg hp hs (i+d)]

theorem lag_prefix_spacing (h : ∀ i, 2^a i*x (i+1) = 3*x i+1)
    (ho : ∀ i, Odd (x i)) (hi : Injective x) {g : ℕ} (hg : 0 < g) :
    ∀ᶠ d : ℕ in atTop, ¬ (PrefixLag x d ∧ PrefixLag x (d+g)) := by
  exact lag_spacing_of_resonance _ (fun _ he => lag_prefix_resonance h ho hi he) hg

end FormalDerivativeCollatz.Coupling
