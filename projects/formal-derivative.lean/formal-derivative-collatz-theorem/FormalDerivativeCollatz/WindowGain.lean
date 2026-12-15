import FormalDerivativeCollatz.WindowSlope

/-! A gain exceeding one grid step forces a two-sided witness inside
the same block. The future test stops at the fixed right endpoint. -/

namespace FormalDerivativeCollatz

open Finset
set_option autoImplicit false
set_option maxHeartbeats 900000

theorem slope_grid_upper (a : ℕ → ℕ) (m d : ℕ) :
    prefixSlope a (m+d) ≤ prefixSlope a m * 3^d := by
  rw [prefixSlope_concat]
  apply mul_le_mul_of_nonneg_left _ (prefixSlope_pos a m).le
  unfold prefixSlope
  exact div_le_self (by positivity) (one_le_pow₀ (by norm_num))

theorem window_inside_gain {x a : ℕ → ℕ}
    (h : ∀ i, 2^a i*x (i+1) = 3*x i+1) (ho : ∀ i, Odd (x i))
    {m p K : ℕ} (hg : prefixSlope a m * 3^(25*p) < prefixSlope a (m+25*p*K)) :
    ∃ j < K, 0 < j ∧ WindowPass p (p*(K-j)) (x (m+25*p*j)) := by
  classical
  let f := fun i => prefixSlope a (m+25*p*i)
  have hs : ∃ j, f 0 < f j := by
    refine ⟨K,?_⟩
    have hx : prefixSlope a m ≤ prefixSlope a m * 3^(25*p) :=
      le_mul_of_one_le_right (prefixSlope_pos a m).le (one_le_pow₀ (by norm_num))
    simpa [f] using hx.trans_lt hg
  let j := Nat.find hs
  have hh : f 0 < f j := Nat.find_spec hs
  have hj : 0 < j := Nat.pos_of_ne_zero (fun he => (lt_irrefl (f 0)) (he ▸ hh))
  have ht : j ≤ K := Nat.find_min' hs (by
    have hx : prefixSlope a m ≤ prefixSlope a m * 3^(25*p) :=
      le_mul_of_one_le_right (prefixSlope_pos a m).le (one_le_pow₀ (by norm_num))
    simpa [f] using hx.trans_lt hg)
  have hp : f (j-1) ≤ f 0 := le_of_not_gt (Nat.find_min hs (show j-1 < j by omega))
  have he : m+25*p*(j-1)+25*p = m+25*p*j := by
    rw [add_assoc,← Nat.mul_succ,show (j-1).succ = j by omega]
  have hb : f j < f K := by
    have hl := slope_grid_upper a (m+25*p*(j-1)) (25*p)
    rw [he] at hl
    have hm : f (j-1) ≤ prefixSlope a m := by simpa [f] using hp
    exact (hl.trans (mul_le_mul_of_nonneg_right hm (by positivity))).trans_lt hg
  refine ⟨j,lt_of_le_of_ne ht (fun eq => hb.ne (congrArg f eq)),hj,?_⟩
  have hnext : m+25*p*j+25*(p*(K-j)) = m+25*p*K := by
    rw [add_assoc,← mul_assoc,← mul_add,Nat.add_sub_of_le ht]
  have hw := window_of_slope_steps h ho (m := m+25*p*(j-1)) (p := p) (q := p*(K-j))
    (by rw [he]; exact hp.trans hh.le) (by rw [he,hnext]; exact hb.le)
  rwa [he] at hw

end FormalDerivativeCollatz
