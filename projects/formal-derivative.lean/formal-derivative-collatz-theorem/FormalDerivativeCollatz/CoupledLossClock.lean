import FormalDerivativeCollatz.CoupledLossSync

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

variable {x a : ℕ → ℕ} {i j u v H N : ℕ}

/-- The logarithmic height gains at most one bit per odd step. -/
theorem loss_height_mul {y w r : ℕ} (hw : 0 < w) (he : y ≤ 2^r*w) :
    Nat.log 2 y ≤ r + Nat.log 2 w := by
  have hh := Nat.log_mono_right (b := 2) he
  have hd : Nat.log 2 (2^r*w) = r + Nat.log 2 w := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · rw [pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hw.ne')
    · rw [add_assoc,pow_add]
      exact Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) w)
        (by positivity)
  exact hh.trans hd.le

/-- Every target has bounded height even when the earlier input is
    arbitrarily large. The later endpoint pays for both possible orders. -/
theorem loss_target_height (h : ∀ t, 2^a t*x (t+1) = 3*x t+1)
    (ho : ∀ t, Odd (x t)) (hi : i < N) (hj : j < N)
    (hl : dyadLoss (x i) (x j) = 1) :
    Nat.log 2 (x j) ≤ 7*N ∧ Nat.log 2 (x j) ≤ Nat.log 2 (x i) ∧
      ∃ k : ℕ, x i / 2^k = x j := by
  have hp (t : ℕ) : 0 < x t := by have := Nat.odd_iff.mp (ho t); omega
  obtain ⟨k,hk,hl,hu⟩ := (lag_loss_nat (hp j)).mp hl
  have hlt := (Nat.le_mul_of_pos_left (x j) (by positivity : 0 < 2^k)).trans_lt hl
  have hw := Nat.log_mono_right (b := 2) hlt.le
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hc := (dyad_loss_prefix (hp j) hl hu).1
  refine ⟨?_,hw,t+1,hc⟩
  rcases lt_trichotomy i j with hij|hij|hij
  · have hh := shared_prefix_height (i := 0) h ho hij (by simp : x i / 2^0 = x (0+i))
      (by simpa using hc : x i / 2^(t+1) = x (0+j))
    simp only [zero_add] at hh
    omega
  · subst j
    exact (lt_irrefl _ hlt).elim
  have hh := shared_prefix_height (i := 0) h ho hij (by simpa using hc : x i / 2^(t+1) = x (0+j))
    (by simp : x i / 2^0 = x (0+i))
  simp only [zero_add] at hh
  omega

/-- Target clock. The subtraction is exact at every crossing target. -/
def lossClock (x : ℕ → ℕ) (N j : ℕ) : ℕ := 7*N+2*j-Nat.log 2 (x j)

theorem loss_clock_order (h : ∀ t, 2^a t*x (t+1) = 3*x t+1)
    (ho : ∀ t, Odd (x t)) (hv : Nat.log 2 (x v) ≤ 7*N)
    (hc : lossClock x N j ≤ lossClock x N v + H) : j ≤ v + H := by
  rcases le_total v j with hj|hj
  · have hp : 0 < x v := by have := Nat.odd_iff.mp (ho v); omega
    have hh := loss_height_mul hp (prefix_shift_height h ho hj)
    unfold lossClock at hc
    omega
  omega

theorem loss_bucket_step {b c : ℕ} (hH : 0 < H) (he : b/H = c/H) : b ≤ c+H := by
  have hb := Nat.mod_add_div b H
  rw [he] at hb
  have hc := Nat.mod_add_div c H
  have hd := Nat.mod_lt b hH
  omega

end FormalDerivativeCollatz.Coupling
