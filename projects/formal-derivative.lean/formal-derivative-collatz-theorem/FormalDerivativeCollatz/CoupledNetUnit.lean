import FormalDerivativeCollatz.CoupledNetCycle

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

variable {x a : ℕ → ℕ} {i r N : ℕ}

/-- Equality after restoring the additive unit is essential here. -/
theorem net_last_odd {y a : ℕ} (hy : 1 < y) (he : 2^a = 3*y+1) :
    dyadLoss y 1 = 1 := by
  have ha : 2 < a := by
    by_contra! hn
    have ht := Nat.pow_le_pow_right (by decide : 0 < 2) hn
    omega
  have ht : 2^a = 2^(a-2)*4 := by
    rw [show 2^(a-2)*4 = 2^(a-2)*2^2 by ring,← pow_add,Nat.sub_add_cancel ha.le]
  apply (lag_loss_nat (by decide : 0 < 1)).mpr
  exact ⟨a-2,by omega,by omega,by norm_num; omega⟩

theorem net_unit_step (x : ℕ → ℕ) {i d : ℕ} (hi : 0 < x i) (he : x (i+d) = 1) :
    netStep x i d = -(dyadLoss (x i) 1 : ℤ) := by
  have hh : dyadLoss 1 (x i) = 0 := by
    have ha := dyad_loss_one (v := 1) hi
    by_contra hn
    obtain ⟨k,_,hl,_⟩ := (lag_loss_nat hi).mp (show dyadLoss 1 (x i) = 1 by omega)
    exact (not_lt_of_ge (show 1 ≤ 2^k*x i by exact Nat.mul_pos (by positivity) hi)) hl
  simp [netStep,he,hh]

/-- The coefficient is independent of the observation length after the
    first hit; every nontrivial trajectory reaching one contributes. -/
theorem net_hit_lag (h : ∀ t, 2^a t*x (t+1) = 3*x t+1)
    (ho : ∀ t, Odd (x t)) (hr : x r = 1) {d m : ℕ} (hd : r ≤ d) (hm : r ≤ m) :
    netLag x 0 m d = -(∑ t ∈ range r, (dyadLoss (x t) 1 : ℤ)) := by
  have hp (t : ℕ) : 0 < x t := by have := Nat.odd_iff.mp (ho t); omega
  have he (t : ℕ) (ht : r ≤ t) : x t = 1 := by
    simpa only [Nat.add_sub_of_le ht] using odd_hit_persists h ho hr (t-r)
  have hz : dyadLoss 1 1 = 0 := by decide
  unfold netLag
  rw [← Nat.add_sub_of_le hm,sum_range_add]
  have ht : (∑ t ∈ range (m-r), netStep x (0+(r+t)) d) = 0 := by
    apply sum_eq_zero
    intro t _
    rw [net_unit_step x (hp _) (he _ (by omega)),he (0+(r+t)) (by omega),hz]
    simp
  rw [ht,add_zero,← sum_neg_distrib]
  apply sum_congr rfl
  intro t _
  rw [zero_add,net_unit_step x (hp _) (he _ (by omega))]

theorem net_hit_negative (h : ∀ t, 2^a t*x (t+1) = 3*x t+1)
    (ho : ∀ t, Odd (x t)) (hx : 1 < x 0) (hr : x r = 1) (hN : r ≤ N) :
    netBox x 0 N N N ≤ -(N:ℤ) := by
  obtain ⟨i,_,hi,hj,hk⟩ := window_crossing (fun t => 1 < x t)
    (Nat.zero_le r) hx (by omega)
  have ht : x (i+1) = 1 := by change ¬ 1 < x (i+1) at hk; have := Nat.odd_iff.mp (ho (i+1)); omega
  have ha := h i
  rw [ht,mul_one] at ha
  have hw : (1:ℤ) ≤ ∑ t ∈ range r, (dyadLoss (x t) 1 : ℤ) := by
    have hl := single_le_sum (f := fun t => (dyadLoss (x t) 1 : ℤ))
      (fun _ _ => by positivity) (mem_range.mpr hi)
    rwa [net_last_odd hj ha,Nat.cast_one] at hl
  calc
    _ ≤ ∑ _t ∈ range N, (-1:ℤ) := by
      apply sum_le_sum
      intro t _
      rw [net_hit_lag h ho hr (by omega) hN]
      exact neg_le_neg hw
    _ = _ := by simp

end FormalDerivativeCollatz.Coupling
