import FormalDerivativeCollatz.ComplementWindows

/-! 二进制数位和奇偶性给出的配对指数。每两个配对之间强制一次换序，
同时每个二幂长度的前缀都紧跟着它的逐位互补。 -/

namespace FormalDerivativeCollatz

open Finset Function
set_option autoImplicit false
set_option maxHeartbeats 700000

open Filter

/-- 偶校验取 1，奇校验取 2。 -/
def digitPair (i : ℕ) : ℕ :=
  if h : i = 0 then 1 else
    if i % 2 = 0 then digitPair (i/2) else 3 - digitPair (i/2)
termination_by i
decreasing_by all_goals omega

theorem digitPair_even (i : ℕ) : digitPair (2*i) = digitPair i := by
  by_cases hi : i = 0
  · simp [hi]
  rw [digitPair]
  simp [hi]

theorem digitPair_odd (i : ℕ) : digitPair (2*i+1) = 3 - digitPair i := by
  rw [digitPair]
  simp [show (2*i+1)/2 = i by omega, show (2*i+1)%2 = 1 by omega]

theorem digitPair_range (i : ℕ) : digitPair i = 1 ∨ digitPair i = 2 := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hz : i = 0
    · subst i; rw [digitPair]; simp
    have hr := ih (i/2) (by omega)
    rw [digitPair]
    split_ifs <;> omega

theorem digitPair_complement (k j : ℕ) (hj : j < 2^k) :
    digitPair (2^k+j) ≠ digitPair j := by
  induction k generalizing j with
  | zero =>
    rw [pow_zero] at hj ⊢
    rw [show j = 0 by omega]
    have h0 : digitPair 0 = 1 := by rw [digitPair]; simp
    simpa [h0] using (show digitPair (2*0+1) ≠ 1 from by rw [digitPair_odd,h0]; decide)
  | succ k ih =>
    rw [pow_succ'] at hj ⊢
    have hm := ih (j/2) (by omega)
    have hl := digitPair_range (2^k+j/2)
    have hr := digitPair_range (j/2)
    rcases Nat.even_or_odd j with ⟨t,ht⟩|⟨t,ht⟩
    · rw [show 2*2^k+j = 2*(2^k+j/2) by omega]
      calc
        _ = digitPair (2^k+j/2) := digitPair_even _
        _ ≠ digitPair (j/2) := hm
        _ = digitPair j := by simpa only [show 2*(j/2) = j by omega] using
          (digitPair_even (j/2)).symm
    · rw [show 2*2^k+j = 2*(2^k+t)+1 by omega, ht, digitPair_odd, digitPair_odd]
      rw [show j/2 = t by omega] at hl hr hm
      omega

theorem digitPair_changes (r : ℕ) : r ≤ shiftDefects (fun j => digitPair (2*j)) 1 (2*r) := by
  simp only [digitPair_even, shiftDefects]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 2*r.succ = 2*r+1+1 by omega,sum_range_succ,sum_range_succ]
    have he : digitPair (2*r) ≠ digitPair (1+2*r) := by
      rw [Nat.add_comm 1, digitPair_even, digitPair_odd]
      have := digitPair_range r
      omega
    simp only [he, ↓reduceIte]
    omega

theorem digitPair_contrast :
    Summable (fun i => (prefixSlope digitPair i)⁻¹) ∧
    (∀ r, ∃ n : ℕ, Odd n ∧ Realizes (branchBlock digitPair 0 r) n) ∧
    (∀ n : ℕ, ∃ r, ¬ Realizes (branchBlock digitPair 0 r) n) := by
  apply complementary_pair_contrast
  · intro i
    have := digitPair_range i
    omega
  · intro j
    rw [digitPair_even,digitPair_odd]
    have := digitPair_range j
    omega
  · rw [frequently_atTop]
    intro N
    refine ⟨2^N, (Nat.lt_two_pow_self).le, 2^N, Nat.two_pow_pos _, by omega, ?_⟩
    intro j hj
    rw [digitPair_even,digitPair_even]
    exact (digitPair_complement N j hj).symm

end FormalDerivativeCollatz
