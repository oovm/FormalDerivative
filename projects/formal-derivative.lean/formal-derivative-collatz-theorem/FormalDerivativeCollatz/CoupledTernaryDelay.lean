import FormalDerivativeCollatz.CoupledTernaryCompare

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- No cutoff on either length of a competing odd-then-even path. -/
theorem ternary_run_delay {L : ℕ} (hL : 0 < L) :
    ∃ n : ℕ, 0 < n ∧ n < 2^(13*L) ∧ 3^(6*L) ∣ n ∧ 2^L ∣ n+1 ∧
      ∀ t ≤ L, n ≤ shortcut^[t] n ∧ oddSteps t n = t ∧
        ∀ a b : ℕ, 3^a ∣ 2^b*shortcut^[t] n+1 →
          3^a*(n+1) ≤ 2^a*(2^b*shortcut^[t] n+1) := by
  obtain ⟨n,hp,h₂,h₃,hn⟩ := ternary_start L hL
  refine ⟨n,hp,hn,h₃,h₂,?_⟩
  intro t ht
  have he := odd_shift_prefix h₂ ht
  have hy : n ≤ shortcut^[t] n := by
    have hl := Nat.mul_le_mul_right (n+1) (Nat.pow_le_pow_left (by decide : 2 ≤ 3) t)
    have := Nat.le_of_mul_le_mul_left (hl.trans_eq he.symm) (Nat.two_pow_pos t)
    omega
  obtain ⟨w,hw⟩ := (pow_dvd_pow 2 ht).trans h₂
  refine ⟨hy,(shifted_odd_run t hw).2,?_⟩
  intro a b hd
  by_contra! hs
  have hb := ternary_run_cost hp hy hn hd hs
  exact hs.not_ge (ternary_run_compare hd he (ternary_run_remainder he h₃ ht hd hb))

theorem ternary_no_smaller {L : ℕ} (hL : 0 < L) :
    ∃ n : ℕ, 0 < n ∧ n < 2^(13*L) ∧ 2^L ∣ n+1 ∧
      ∀ t ≤ L, ∀ a b w : ℕ, 3^a*w = 2^b*shortcut^[t] n+1 → n+1 ≤ 2^a*w := by
  obtain ⟨n,hp,hn,_,hd,h⟩ := ternary_run_delay hL
  refine ⟨n,hp,hn,hd,?_⟩
  intro t ht a b w he
  have hg := (h t ht).2.2 a b ⟨w,he.symm⟩
  rw [← he,mul_left_comm (2^a)] at hg
  exact Nat.le_of_mul_le_mul_left hg (by positivity)

end FormalDerivativeCollatz.Coupling
