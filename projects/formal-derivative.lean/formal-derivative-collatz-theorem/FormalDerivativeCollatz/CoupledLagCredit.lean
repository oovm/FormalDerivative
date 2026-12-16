import FormalDerivativeCollatz.CoupledThirdSource

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- Fix the time origin, the odd lag and an integer cut. The first m
    odd steps are allowed to vary by the inverse stopping test on THIS
    history. The lifted value at the start must lie strictly below the cut. -/
def lagCredit (x : ℕ → ℕ) (i d m : ℕ) (k : ℤ) : Prop :=
  0 < m ∧ m ≤ d ∧ lagLevel x i d < k ∧
    (k:ℝ) ≤ d*binaryAngle + lagTail x (i+m) - lagTail x (i+d+1)

variable {x a : ℕ → ℕ} {i d m n j : ℕ} {k : ℤ}

theorem lag_credit_one (hd : 0 < d) :
    lagCredit x i d 1 k ↔ lagLevel x i d < k ∧ (k:ℝ) ≤ lagLevel x (i+1) d := by
  unfold lagCredit
  rw [lag_tail_level x (i+1) d, Nat.add_right_comm i 1 d]
  simp [show 1 ≤ d from hd]

theorem lag_credit_down (hp : ∀ t, 0 < x t) (hc : lagCredit x i d m k)
    (hn : 0 < n) (hm : n ≤ m) : lagCredit x i d n k := by
  obtain ⟨_,hd,hl,hu⟩ := hc
  refine ⟨hn,hm.trans hd,hl,?_⟩
  have hh := (lag_tail_decreases hp).antitone (Nat.add_le_add_left hm i)
  linarith only [hh,hu]

theorem lag_credit_iff_loss (h : ∀ t, 2^a t*x (t+1) = 3*x t+1)
    (hp : ∀ t, 0 < x t) (hd : 0 < d) :
    (∃ k : ℤ, lagCredit x i d 1 k) ↔ dyadLoss (x i) (x (i+d)) = 1 := by
  simp only [lag_credit_one hd,lag_up_iff h hp]

/-- Every charged step is paid for by the single additive error at
    the destination. The input error at i is included. -/
theorem lag_credit_payment (hc : lagCredit x i d m k) :
    (∑ j ∈ range m, lagError (x (i+j))) < lagError (x (i+d)) := by
  have ha := lag_tail_level x i m
  unfold lagLevel at ha
  have hb := lag_tail_level x i d
  have hs := lag_tail_step x (i+d)
  linarith only [ha,hb,hs,hc.2.2.1,hc.2.2.2]

/-- This comparison is deterministic. Neither escape nor a lower
    bound on any orbit value is needed. -/
theorem lag_credit_lock (hp : ∀ t, 0 < x t) (hc : lagCredit x i d m k)
    (hl : i < j) (hu : j ≤ i+m) : (k:ℝ) ≤ lagLevel x j d := by
  rw [lag_tail_level]
  have hm := (lag_tail_decreases hp).antitone
  have ha := hm hu
  have hb := hm (show i+d+1 ≤ j+d by omega)
  linarith only [ha,hb,hc.2.2.2]

theorem lag_credit_disjoint (hp : ∀ t, 0 < x t) (hc : lagCredit x i d m k)
    (hc' : lagCredit x j d n k) (hl : i < j) : i+m < j := by
  exact lt_of_not_ge fun hu => hc'.2.2.1.not_ge (lag_credit_lock hp hc hl hu)

end FormalDerivativeCollatz.Coupling
