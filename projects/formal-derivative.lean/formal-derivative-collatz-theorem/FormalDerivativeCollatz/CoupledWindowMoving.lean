import FormalDerivativeCollatz.CoupledWindowCollision

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

variable {x a : ℕ → ℕ} {b d i : ℕ}

/-- On a reverse lag every forward row on a short-error tail must
    spend less than the same rotation defect, even at its first successor. -/
theorem window_forward_cost (h : ∀ j, 2^a j*x (j+1) = 3*x j+1)
    (ho : ∀ j, Odd (x j)) (hi : Injective x) (hb : lagTail x b < 1)
    (hbi : b ≤ i) (hd : 0 < d) (hf : dyadLoss (x (i+d)) (x i) = 1)
    {k : ℤ} (hl : 0 < (k:ℝ) - d*binaryAngle) (hu : (k:ℝ) - d*binaryAngle < 1) :
    lagError (x (i+1)) < (k:ℝ) - d*binaryAngle := by
  have hp (r : ℕ) : 0 < x r := by have := Nat.odd_iff.mp (ho r); omega
  have hs := lag_error_summable h ho hi
  obtain ⟨l,h₁,h₂⟩ := (lag_down_iff h hp i d).mp hf
  have hh := (window_level_bounds hp hs hb (show b ≤ i+1 by omega) hd).1.trans_le h₁
  have he := h₂.trans (window_level_bounds hp hs hb hbi hd).2
  have hkl : k = l := by
    have : k < l+1 := by exact_mod_cast (show (k:ℝ) < l+1 by linarith)
    have : l < k+1 := by exact_mod_cast (show (l:ℝ) < k+1 by linarith)
    omega
  subst l
  have ht := h₁.lt_of_ne (window_no_tie h ho hi hd _ _)
  rw [lag_tail_level] at ht
  linarith only [ht,lag_tail_step x (i+1),
    (lag_tail_decreases hp).antitone (show i+1+1 ≤ i+1+d by omega)]

/-- A late forward collision cannot use even one bounded target.
    The bound is uniform over all forward rows, not a fixed list of rows. -/
theorem window_moving (h : ∀ j, 2^a j*x (j+1) = 3*x j+1)
    (ho : ∀ j, Odd (x j)) (hi : Injective x) (hb : lagTail x b < 1) (B : ℕ) :
    ∀ᶠ d : ℕ in atTop, ReverseLag x d → ∀ i, b ≤ i →
      dyadLoss (x (i+d)) (x i) = 1 → B < x i ∧ B < x (i+1) := by
  have hp (r : ℕ) : 0 < x r := by have := Nat.odd_iff.mp (ho r); omega
  let S := Icc 1 (3*B+1)
  have hn : S.Nonempty := ⟨1,mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
  obtain ⟨v,hv,hm⟩ := exists_min_image S lagError hn
  have he := lt_min (lag_error_pos (show 0 < v from (mem_Icc.mp hv).1)) zero_lt_one
  filter_upwards [lag_reverse_resonance h ho hi he,eventually_gt_atTop 0] with d hr hd
  intro hr' i hbi hf
  obtain ⟨k,hl,hu⟩ := hr hr'
  have ht := window_forward_cost h ho hi hb hbi hd hf hl (lt_min_iff.mp hu).2
  have hh : 3*B+1 < x (i+1) := by
    by_contra! hh
    exact (ht.trans (lt_min_iff.mp hu).1).not_ge
      (hm _ (mem_Icc.mpr ⟨hp _,hh⟩))
  have hle := Nat.le_mul_of_pos_left (x (i+1)) (by positivity : 0 < 2^a i)
  rw [h i] at hle
  omega

end FormalDerivativeCollatz.Coupling
