import FormalDerivativeCollatz.BlockCount

/-! 平移到全一分支的不动点 −1。相邻奇数端点用同一个整数商表示，
不必为每个窗口另取一个实现。 -/

namespace FormalDerivativeCollatz

open Finset Function
set_option autoImplicit false
set_option maxHeartbeats 700000

theorem unit_run_transport (x a : ℕ → ℕ)
    (h : ∀ i, 2 ^ a i * x (i + 1) = 3 * x i + 1) {i t : ℕ}
    (hw : ∀ k < t, a (i + k) = 1) :
    2 ^ t * (x (i + t) + 1) = 3 ^ t * (x i + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have he := h (i + t)
    rw [hw t (by omega), pow_one] at he
    have hs : 2 * (x (i + t.succ) + 1) = 3 * (x (i + t) + 1) := by
      change 2 * (x (i + t + 1) + 1) = 3 * (x (i + t) + 1)
      omega
    rw [pow_succ, mul_assoc, hs, mul_left_comm,
      ih (fun k hk => hw k (by omega)), pow_succ' 3, mul_assoc]

theorem unit_run_factor (x a : ℕ → ℕ)
    (h : ∀ i, 2 ^ a i * x (i + 1) = 3 * x i + 1)
    (ho : ∀ i, Odd (x i)) {i t : ℕ}
    (hw : ∀ k < t, a (i + k) = 1) :
    ∃ u : ℕ, 0 < u ∧ x i + 1 = 2 ^ (t + 1) * u ∧
      x (i + t) + 1 = 2 * 3 ^ t * u := by
  have he := unit_run_transport x a h hw
  have hd : 2 ^ (t + 1) ∣ 3 ^ t * (x i + 1) := by
    rw [← he, pow_succ]
    exact Nat.mul_dvd_mul_left _ (by obtain ⟨v,hv⟩ := ho (i+t); omega)
  obtain ⟨u,hu⟩ := ((coprime_two_pow_three (t+1)).pow_right t).dvd_of_dvd_mul_left hd
  refine ⟨u, Nat.pos_of_ne_zero (by intro hz; simp [hz] at hu), hu, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos t)
  rw [he, hu, pow_succ]
  ring

theorem unit_run_height (x a : ℕ → ℕ)
    (h : ∀ i, 2 ^ a i * x (i + 1) = 3 * x i + 1)
    (ho : ∀ i, Odd (x i)) {i t : ℕ}
    (hw : ∀ k < t, a (i + k) = 1) :
    2 ^ (i + t + 1) ≤ 3 ^ i * (x 0 + 1) := by
  obtain ⟨u,hu,he,_⟩ := unit_run_factor x a h ho hw
  refine le_trans ?_ (shifted_orbit_envelope x a h ho i i le_rfl)
  rw [Nat.add_assoc, pow_add, he]
  exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hu)

end FormalDerivativeCollatz
