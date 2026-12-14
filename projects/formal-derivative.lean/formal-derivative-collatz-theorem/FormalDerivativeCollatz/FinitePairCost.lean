import FormalDerivativeCollatz.PairDual

/-! A finite height test: no hypothesis on any digit after the window.
This distinguishes a freely lifted full-rank word from a prefix that
fits the prescribed entry height. -/

namespace FormalDerivativeCollatz

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {u : ℕ → ℕ} {k r : ℕ}

theorem finite_pair_envelope (h0 : 0 < u 0)
    (h : ∀ i < k, 9*u i ≤ 8*u (i+1) ∧ 8*u (i+1) ≤ 9*u i+1) :
    0 < u k ∧ 8^k*(u k+1) ≤ 9^k*(u 0+1) := by
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    obtain ⟨hp,hu⟩ := ih (fun j hj => h j (by omega))
    have hs := h k (by omega)
    have ht : 8*(u (k+1)+1) ≤ 9*(u k+1) := by omega
    refine ⟨by omega,?_⟩
    rw [pow_succ 8,pow_succ' 9,mul_assoc,mul_assoc]
    exact (Nat.mul_le_mul_left _ ht).trans (by rw [mul_left_comm]; exact Nat.mul_le_mul_left 9 hu)

theorem finite_zero_run_cost (h0 : 0 < u 0)
    (h : ∀ i < k, 9*u i ≤ 8*u (i+1) ∧ 8*u (i+1) ≤ 9*u i+1)
    (hz : ∀ j < r, 8*u (k+j+1) = 9*u (k+j)) :
    8^(k+r) < 9^k*(u 0+1) := by
  obtain ⟨hp,hu⟩ := finite_pair_envelope h0 h
  have ht : 8^r*u (k+r) = 9^r*u k := by
    clear hu
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ 8,pow_succ' 9,← add_assoc k r 1,mul_assoc,hz r (by omega),
        mul_left_comm,ih (fun j hj => hz j (by omega)),mul_assoc]
  have hd : 8^r ∣ u k := by
    apply (((show Nat.Coprime 8 9 by decide).pow_left r).pow_right r).dvd_of_dvd_mul_left
    rw [← ht]
    exact dvd_mul_right _ _
  rw [pow_add]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_le
    (Nat.le_of_dvd hp hd)) (by positivity)) hu

theorem finite_pair_nonzero {s : ℕ} (h0 : 0 < u 0) (hs : u 0+1 ≤ 8^s)
    (h : ∀ i < k+r, 9*u i ≤ 8*u (i+1) ∧ 8*u (i+1) ≤ 9*u i+1)
    (hr : k+s ≤ r) : ∃ j < r, 8*u (k+j+1) = 9*u (k+j)+1 := by
  by_contra! hn
  have hz (j : ℕ) (hj : j < r) : 8*u (k+j+1) = 9*u (k+j) := by
    have := h (k+j) (by omega)
    have := hn j hj
    omega
  have hb := finite_zero_run_cost h0 (fun i hi => h i (by omega)) hz
  apply hb.not_ge
  calc
    _ ≤ (8*8)^k*8^s := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) k) hs
    _ = 8^(k+k+s) := by rw [mul_pow,← pow_add,← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

end FormalDerivativeCollatz
