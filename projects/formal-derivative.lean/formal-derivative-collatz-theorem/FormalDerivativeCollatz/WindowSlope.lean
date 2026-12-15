import FormalDerivativeCollatz.TwoSidedWindow
import FormalDerivativeCollatz.CrossingFamily
import FormalDerivativeCollatz.MarkedPrefix
import FormalDerivativeCollatz.SlopeGlide

/-! Two consecutive noncontracting segments impose the two congruence
tests on their shared odd endpoint, without a bound on the added terms. -/

namespace FormalDerivativeCollatz

open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {x a : ℕ → ℕ}

private theorem grid_sum_bound {p : ℕ} (hs : 1 ≤ prefixSlope a (25*p)) :
    ∑ i ∈ range (25*p), a i ≤ 40*p := by
  unfold prefixSlope at hs
  rw [le_div_iff₀ (by positivity),one_mul] at hs
  have h₁ : (2:ℕ)^(∑ i ∈ range (25*p), a i) ≤ 3^(25*p) := by exact_mod_cast hs
  have h₂ : (3:ℕ)^(25*p) ≤ 2^(40*p) := by
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (h₁.trans h₂)

private theorem grid_future (h : ∀ i, 2^a i*x (i+1) = 3*x i+1)
    (ho : ∀ i, Odd (x i)) {q : ℕ} (hs : 1 ≤ prefixSlope a (25*q)) :
    25*q ≤ oddSteps (40*q) (x 0) := by
  have count (m : ℕ) : oddSteps (∑ i ∈ range m, a i) (x 0) = m := by
    induction m with
    | zero => simp [oddSteps]
    | succ m ih =>
      rw [sum_range_succ,oddSteps_concat,ih,odd_clock_realization h ho,
        oddSteps_odd_run (ho m) (ho _) (h m)]
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (grid_sum_bound hs)
  rw [hd,oddSteps_concat,count]
  omega

private theorem grid_past (h : ∀ i, 2^a i*x (i+1) = 3*x i+1)
    (ho : ∀ i, Odd (x i)) {p : ℕ} (hs : 1 ≤ prefixSlope a (25*p)) :
    ∃ w ∈ arrivalWords (40*p) (25*p),
      2^w.sum*x (25*p) ≡ weight w [MOD 3^(25*p)] := by
  have hp := realizes_pos_of_odd _ _ (ho 0) (realizes_branchBlock x a h ho 0 (25*p))
  refine ⟨branchBlock a 0 (25*p),mem_arrivalWords hp (branchBlock_length _ _ _) ?_,?_⟩
  · rw [branchBlock_sum_zero]; exact grid_sum_bound hs
  · rw [branchBlock_sum_zero,orbit_offset h,markedOffset_eq_weight]
    exact Nat.ModEq.symm (by simp [Nat.ModEq])

theorem window_of_slope_steps (h : ∀ i, 2^a i*x (i+1) = 3*x i+1)
    (ho : ∀ i, Odd (x i)) {m p q : ℕ}
    (hl : prefixSlope a m ≤ prefixSlope a (m+25*p))
    (hr : prefixSlope a (m+25*p) ≤ prefixSlope a (m+25*p+25*q)) :
    WindowPass p q (x (m+25*p)) := by
  have aux (i : ℕ) (k : ℕ) (hi : prefixSlope a i ≤ prefixSlope a (i+k)) :
      1 ≤ prefixSlope (fun j => a (i+j)) k := by
    rw [prefixSlope_concat] at hi
    exact (le_mul_iff_one_le_right (prefixSlope_pos a i)).mp hi
  have shift (i j : ℕ) : 2^a (i+j)*x (i+(j+1)) = 3*x (i+j)+1 := by
    rw [← add_assoc]; exact h _
  refine ⟨grid_past (x := fun j => x (m+j)) (shift m) (fun j => ho _) (aux _ _ hl),?_⟩
  simpa only [Nat.add_zero] using grid_future (x := fun j => x (m+25*p+j))
    (shift (m+25*p)) (fun j => ho _) (aux _ _ hr)

end FormalDerivativeCollatz
