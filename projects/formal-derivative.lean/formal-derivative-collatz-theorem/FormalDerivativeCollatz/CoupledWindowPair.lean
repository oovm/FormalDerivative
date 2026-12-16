import FormalDerivativeCollatz.CoupledWindowCross

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

variable {x a : ℕ → ℕ} {i j b d : ℕ}

/-- Two forward losses on one lag force a reverse loss strictly between
    them. The two forward comparisons need not remove the same bits. -/
theorem window_between (h : ∀ j, 2^a j*x (j+1) = 3*x j+1)
    (ho : ∀ j, Odd (x j)) (hi : Injective x) (hb : lagTail x b < 1)
    (hd : 0 < d) (hbi : b ≤ i) (hij : i < j)
    (hu : dyadLoss (x (i+d)) (x i) = 1) (hv : dyadLoss (x (j+d)) (x j) = 1) :
    ∃ t, i < t ∧ t < j ∧ dyadLoss (x t) (x (t+d)) = 1 := by
  have hp (r : ℕ) : 0 < x r := by have := Nat.odd_iff.mp (ho r); omega
  have hs := lag_error_summable h ho hi
  obtain ⟨k,h₁,h₂⟩ := (lag_down_iff h hp i d).mp hu
  obtain ⟨l,h₃,h₄⟩ := (lag_down_iff h hp j d).mp hv
  have he : k = l := by
    have hk := (window_level_bounds hp hs hb (show b ≤ i+1 by omega) hd).1.trans_le h₁
    have hl := (window_level_bounds hp hs hb (show b ≤ j+1 by omega) hd).1.trans_le h₃
    have hk' := h₂.trans (window_level_bounds hp hs hb hbi hd).2
    have hl' := h₄.trans (window_level_bounds hp hs hb (show b ≤ j by omega) hd).2
    have : k < l+1 := by exact_mod_cast (show (k:ℝ) < l+1 by linarith)
    have : l < k+1 := by exact_mod_cast (show (l:ℝ) < k+1 by linarith)
    omega
  subst l
  have ht := h₁.lt_of_ne (window_no_tie h ho hi hd (i+1) k)
  obtain ⟨t,ht₁,ht₂,ht₃,ht₄⟩ := window_crossing (fun r => lagLevel x r d < (k:ℝ))
    (show i+1 ≤ j by omega) ht h₄.not_gt
  exact ⟨t,ht₁,ht₂,(lag_up_iff h hp t d).mpr ⟨k,ht₃,le_of_not_gt ht₄⟩⟩

/-- Once a reverse level is below the initial level, a genuine forward
    loss occurs on both sides, on this very lag. -/
theorem window_bracket (h : ∀ j, 2^a j*x (j+1) = 3*x j+1)
    (ho : ∀ j, Odd (x j)) (hi : Injective x) (hd : 0 < d) (hbi : b ≤ i)
    {k : ℤ} (hb : (k:ℝ) < lagLevel x b d)
    (hl : lagLevel x i d < k) (hu : (k:ℝ) ≤ lagLevel x (i+1) d) :
    (∃ j, b ≤ j ∧ j < i ∧ dyadLoss (x (j+d)) (x j) = 1) ∧
    (∃ j, i < j ∧ dyadLoss (x (j+d)) (x j) = 1) := by
  have hp (r : ℕ) : 0 < x r := by have := Nat.odd_iff.mp (ho r); omega
  have hs := lag_error_summable h ho hi
  have hk : 0 < (k:ℝ) - d*binaryAngle := by
    rw [lag_tail_level] at hl
    linarith only [hl,lag_tail_decreases hp (show i < i+d by omega)]
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((lag_tail_zero hs).eventually (gt_mem_nhds hk))
  have hend : lagLevel x (i+1+N) d < k := by
    rw [lag_tail_level]
    linarith only [hN (i+1+N) (by omega),lag_tail_nonneg hp hs (i+1+N+d)]
  have hu' := hu.lt_of_ne (window_no_tie h ho hi hd (i+1) k).symm
  obtain ⟨j,hj,hj',hj₁,hj₂⟩ := window_crossing (fun r => (k:ℝ) < lagLevel x r d)
    hbi hb hl.not_gt
  obtain ⟨t,ht,_,ht₁,ht₂⟩ := window_crossing (fun r => (k:ℝ) < lagLevel x r d)
    (show i+1 ≤ i+1+N by omega) hu' hend.not_gt
  exact ⟨⟨j,hj,hj',(lag_down_iff h hp j d).mpr ⟨k,le_of_not_gt hj₂,hj₁⟩⟩,
    ⟨t,ht,(lag_down_iff h hp t d).mpr ⟨k,le_of_not_gt ht₂,ht₁⟩⟩⟩

end FormalDerivativeCollatz.Coupling
