import FormalDerivativeCollatz.CoupledKeptCrest

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- 只计开始位置严格晚于 b、完成位置早于 n 且未删除的纪录串。 -/
noncomputable def keptInner (x : ℕ) (S : Finset ℕ) (b n : ℕ) : ℕ :=
  ∑ t ∈ range n, if b < t-oddTail x t then
    (if t ∈ S then 0 else crestPay x t) else 0

theorem keptCrest_split {x d : ℕ} (hu : x < 2^d) (S : Finset ℕ) (b n : ℕ) :
    keptCrest x S n ≤ 3*(2*b+d+1) + keptInner x S b n := by
  let c := 2*b+d+1
  have hc : (∑ t ∈ (range n).filter (fun t => t < c), crestPay x t) ≤ 3*c := by
    refine le_trans ?_ (crestSum_bound x c)
    exact sum_le_sum_of_subset fun t ht => mem_range.mpr (mem_filter.mp ht).2
  refine le_trans ?_ (Nat.add_le_add_right hc (keptInner x S b n))
  rw [sum_filter,keptInner,← sum_add_distrib]
  apply sum_le_sum
  intro t _
  by_cases hl : t < c
  · simp only [hl,ite_true]
    split <;> omega
  have ht := oddTail_local (b := b) (t := t) hu (by unfold c at hl; omega)
  simp [hl,ht]

/-- 每个晚期窗口允许事后任删 K 条纪录。窗口右端随 K 放大，
左端与全程纪录的参照起点均不变。 -/
theorem miss_keptInner_window {x d b K : ℕ} (hx : 0 < x) (hn : ¬HitsOne x)
    (hd : 7 ≤ d) (hu : x < 2^d) (hb : 3*(d+1) ≤ b) (S : Finset ℕ) (hS : S.card ≤ K) :
    b < keptInner x S b (2^K * (b+345*(d+b))) := by
  let n := 2^K * (b+345*(d+b))
  have hp := miss_keptCrest hx hn hd hu S n
  have hq : n < 2^K * (345*d + 43*keptCrest x S n) :=
    hp.trans_le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hS))
  have hl : b+345*(d+b) < 345*d + 43*keptCrest x S n := Nat.lt_of_mul_lt_mul_left hq
  have hs := keptCrest_split hu S b n
  change b < keptInner x S b n
  omega

end FormalDerivativeCollatz.Coupling
