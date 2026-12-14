import FormalDerivativeCollatz.CompanionSwap

/-! A three-point observation, with no upper bound at intermediate times. -/
namespace FormalDerivativeCollatz

set_option autoImplicit false
set_option maxHeartbeats 1200000

private theorem offset_swap_bound {M P Q u v w : ℝ}
    (hp : 0 ≤ P) (hq : 0 ≤ Q) (hp' : P ≤ M) (hq' : Q ≤ M) :
    |(M-Q)*(M*u-P*v) - (M-P)*(M*v-Q*w)| ≤
      M^2 * (|u-v| + |v-w|) := by
  have hm := hp.trans hp'
  rw [show (M-Q)*(M*u-P*v) - (M-P)*(M*v-Q*w) =
    M*(M-Q)*(u-v) - Q*(M-P)*(v-w) by ring, mul_add]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg (mul_nonneg hm (sub_nonneg.mpr hq')), sq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_self _ hq) hm) (abs_nonneg _)
  · rw [abs_mul, abs_of_nonneg (mul_nonneg hq (sub_nonneg.mpr hp')), sq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hq' (sub_le_self _ hp) (sub_nonneg.mpr hp') hm) (abs_nonneg _)

variable {a x : ℕ → ℕ} {c : ℕ → ℝ}

theorem MinusCompanion.three_point_repeat (hc : MinusCompanion a c)
    (h : ∀ i, 2^a i * x (i+1) = 3*x i+1) (ho : ∀ i, Odd (x i))
    {i r : ℕ} (hr : 0 < r)
    (hd : (3^r : ℝ)^2 * (|c i-c (i+r)| + |c (i+r)-c (i+r+r)|) < 1) :
    branchBlock a i r = branchBlock a (i+r) r := by
  have ha (t : ℕ) : 0 < a t := (shortcut_odd_run (ho t) (h t) (ho _)).1
  have ht : (3:ℝ) ≤ (3^r : ℝ)^2 := by
    have h₀ : (3:ℝ) ≤ 3^r := by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hr
    nlinarith
  have ha' := abs_nonneg (c i-c (i+r))
  have hb' := abs_nonneg (c (i+r)-c (i+r+r))
  have hb := (mul_le_mul_of_nonneg_right ht (add_nonneg ha' hb')).trans_lt hd
  have hp := hc.close_block_scale ha (i := i) hr
    (by linarith [le_abs_self (c i-c (i+r))])
  have hq := hc.close_block_scale ha (i := i+r) hr
    (by linarith [le_abs_self (c (i+r)-c (i+r+r))])
  have hs := (offset_swap_bound (by positivity) (by positivity) hp.le hq.le
    (u := c i) (v := c (i+r)) (w := c (i+r+r))).trans_lt hd
  let u := branchBlock a i r
  let v := branchBlock a (i+r) r
  have he : |(weight (u ++ v) : ℝ) - (weight (v ++ u) : ℝ)| < 1 := by
    unfold u v
    rw [swap_weight_append,swap_weight_append,branchBlock_length,branchBlock_length]
    push_cast
    rw [hc.block_weight,hc.block_weight]
    convert hs using 2
    <;> ring
  have he₁ : weight (u ++ v) < weight (v ++ u) + 1 := by
    exact_mod_cast (show (weight (u ++ v) : ℝ) < weight (v ++ u) + 1 by
      linarith [(abs_lt.mp he).2])
  have he₂ : weight (v ++ u) < weight (u ++ v) + 1 := by
    exact_mod_cast (show (weight (v ++ u) : ℝ) < weight (u ++ v) + 1 by
      linarith [(abs_lt.mp he).1])
  exact equal_words_of_swap
    (realizes_pos_of_odd _ _ (ho i) (realizes_branchBlock x a h ho i r))
    (realizes_pos_of_odd _ _ (ho (i+r)) (realizes_branchBlock x a h ho (i+r) r))
    (by simp) (show weight (u ++ v) = weight (v ++ u) by omega)

end FormalDerivativeCollatz
