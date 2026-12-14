import FormalDerivativeCollatz.ShiftedRun

/-! 把一段连续指数一与紧随的较大指数合读。相邻两段不能分别选择
二进代表元：中间奇数须同时满足前段的三幂关系和后段的二幂关系。 -/

namespace FormalDerivativeCollatz

open Finset Function
set_option autoImplicit false
set_option maxHeartbeats 700000

theorem unit_run_exit (x a : ℕ → ℕ)
    (h : ∀ i, 2 ^ a i * x (i + 1) = 3 * x i + 1)
    (ho : ∀ i, Odd (x i)) {i t : ℕ}
    (hw : ∀ k < t, a (i + k) = 1)
    {b : ℕ} (hb : 0 < b) (he : a (i+t) = b+1) :
    ∃ u : ℕ, Odd u ∧ x i + 1 = 2 ^ (t + 1) * u ∧
      2 ^ b * x (i+t+1) + 1 = 3 ^ (t+1) * u := by
  obtain ⟨u,_,hu,ht⟩ := unit_run_factor x a h ho hw
  have hs := h (i+t)
  rw [he, pow_succ', mul_assoc] at hs
  have hx : 2 ^ b * x (i+t+1) + 1 = 3 ^ (t+1) * u := by
    rw [pow_succ', mul_assoc]
    rw [mul_assoc] at ht
    omega
  refine ⟨u, ?_, hu, hx⟩
  have hod : Odd (3 ^ (t+1) * u) := by
    rw [← hx]
    obtain ⟨v,hv⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
    rw [hv, pow_succ', mul_assoc]
    exact ⟨_, rfl⟩
  exact (Nat.odd_mul.mp hod).2

theorem unit_run_junction (x a : ℕ → ℕ)
    (h : ∀ i, 2 ^ a i * x (i + 1) = 3 * x i + 1)
    (ho : ∀ i, Odd (x i)) {i t : ℕ}
    (hw : ∀ k < t, a (i + k) = 1)
    {b s : ℕ} (hb : 0 < b) (he : a (i+t) = b+1)
    (hn : ∀ k < s, a (i+t+1+k) = 1) :
    ∃ u v : ℕ, Odd u ∧ 0 < v ∧ x i + 1 = 2 ^ (t+1) * u ∧
      x (i+t+1) + 1 = 2 ^ (s+1) * v ∧
      3 ^ (t+1) * u + 2 ^ b = 2 ^ (b+s+1) * v + 1 := by
  obtain ⟨u,hu,hx,hq⟩ := unit_run_exit x a h ho hw hb he
  obtain ⟨v,hv,hy,_⟩ := unit_run_factor x a h ho hn
  refine ⟨u,v,hu,hv,hx,hy,?_⟩
  rw [Nat.add_assoc b s 1, pow_add 2 b (s+1), mul_assoc (2^b), ← hy, ← hq]
  ring

end FormalDerivativeCollatz
