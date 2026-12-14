import FormalDerivativeCollatz.EscapeCriterion

/-! Rounding a pure multiplier path. A block with no integral carry
has to pay its full binary divisibility at the first index. -/

namespace FormalDerivativeCollatz

open Finset Function
set_option autoImplicit false
set_option maxHeartbeats 800000

def PureScale (a : ℕ → ℕ) (y : ℕ → ℝ) : Prop :=
  ∀ i, (2 : ℝ)^a i * y (i+1) = 3 * y i

noncomputable def roundCost (a : ℕ → ℕ) (y : ℕ → ℝ) (b : ℕ → ℕ) (i : ℕ) : ℝ :=
  3 * |y i - b i| + (2 : ℝ)^a i * |y (i+1) - b (i+1)|

variable {a b : ℕ → ℕ} {y : ℕ → ℝ}

theorem PureScale.no_carry (hy : PureScale a y) {i : ℕ} (h : roundCost a y b i < 1) :
    2^a i * b (i+1) = 3 * b i := by
  have hp : 0 ≤ (2:ℝ)^a i := by positivity
  have hl := mul_le_mul_of_nonneg_left (le_abs_self (y (i+1) - (b (i+1) : ℝ))) hp
  have hr := mul_le_mul_of_nonneg_left (neg_le_abs (y (i+1) - (b (i+1) : ℝ))) hp
  unfold roundCost at h
  have h₁ : 2^a i * b (i+1) < 3 * b i + 1 := by
    exact_mod_cast (show (2:ℝ)^a i * b (i+1) < 3 * b i + 1 by
      linarith only [hy i,h,hr,le_abs_self (y i - (b i : ℝ))])
  have h₂ : 3 * b i < 2^a i * b (i+1) + 1 := by
    exact_mod_cast (show 3 * (b i : ℝ) < (2:ℝ)^a i * b (i+1) + 1 by
      linarith only [hy i,h,hl,neg_le_abs (y i - (b i : ℝ))])
  omega

theorem PureScale.block_dvd (hy : PureScale a y) {m r : ℕ}
    (h : ∀ t < r, roundCost a y b (m+t) < 1) :
    2^(∑ t ∈ range r, a (m+t)) ∣ b m := by
  induction r generalizing m with
  | zero => simp
  | succ r ih =>
    have hs := hy.no_carry (h 0 (by omega))
    rw [Nat.add_zero] at hs
    have hd : 2^(∑ t ∈ range r, a ((m+1)+t)) ∣ b (m+1) := by
      apply ih
      intro t ht
      rw [show m+1+t = m+(t+1) by omega]
      exact h _ (by omega)
    apply ((show Nat.Coprime 2 3 by decide).pow_left _).dvd_of_dvd_mul_left
    rw [sum_range_succ',Nat.add_zero,add_comm, pow_add]
    rw [← hs]
    simpa only [Nat.add_assoc,add_comm 1] using Nat.mul_dvd_mul_left (2^a m) hd

theorem PureScale.forced_carry (hy : PureScale a y) {m r : ℕ}
    (hp : 0 < b m) (hs : b m < 2^(∑ t ∈ range r, a (m+t))) :
    ∃ t < r, 1 ≤ roundCost a y b (m+t) := by
  by_contra! h
  exact hs.not_ge (Nat.le_of_dvd hp (hy.block_dvd h))

end FormalDerivativeCollatz
