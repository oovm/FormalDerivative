import FormalDerivativeCollatz.CoupledCrestReserve

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

set_option maxHeartbeats 1500000

/-- 删去 S 中的完成时刻。加权纪录始终相对于原始轨道。 -/
noncomputable def keptCrest (x : ℕ) (S : Finset ℕ) (n : ℕ) : ℕ :=
  ∑ t ∈ range n, if t ∈ S then 0 else crestPay x t

theorem keptCrest_step (x : ℕ) (S : Finset ℕ) (n : ℕ) :
    keptCrest x S (n+1) = keptCrest x S n + if n ∈ S then 0 else crestPay x n :=
  sum_range_succ _ _

theorem keptCrest_erase (x : ℕ) (S : Finset ℕ) (n : ℕ) :
    keptCrest x (S.erase n) n = keptCrest x S n := by
  apply sum_congr rfl
  intro t ht
  have hne : t ≠ n := (mem_range.mp ht).ne
  simp [mem_erase,hne]

/-- 删除一条记录最多使所需倍率翻倍。不要求删除位置独立于轨道，
也不要求先固定删除数再选前缀。 -/
theorem miss_keptCrest_budget {x d : ℕ} (hx : 0 < x) (hn : ¬HitsOne x)
    (hd : 7 ≤ d) (hu : x < 2^d) (S : Finset ℕ) (n : ℕ) :
    345*d + 43*crestSum x n ≤ 2^S.card * (345*d + 43*keptCrest x S n) := by
  induction n generalizing S with
  | zero =>
    simp only [crestSum,keptCrest,range_zero,sum_empty,mul_zero,add_zero]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  | succ n ih =>
    have hs : crestSum x (n+1) = crestSum x n + crestPay x n := sum_range_succ _ _
    rw [hs,keptCrest_step]
    by_cases h : n ∈ S
    · have hp := miss_crestPay_reserve hx hn hd hu n
      have hi := ih (S.erase n)
      rw [keptCrest_erase] at hi
      rw [ite_eq_left h,add_zero,← card_erase_add_one h,pow_succ',mul_assoc]
      omega
    have hi := ih S
    have hq : 43 * crestPay x n ≤ 2^S.card * (43 * crestPay x n) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    rw [ite_eq_right h,mul_add 43 (keptCrest x S n),← add_assoc (345*d) (43*keptCrest x S n),
      mul_add (2^S.card)]
    omega

theorem miss_keptCrest {x d : ℕ} (hx : 0 < x) (hn : ¬HitsOne x)
    (hd : 7 ≤ d) (hu : x < 2^d) (S : Finset ℕ) (n : ℕ) :
    n < 2^S.card * (345*d + 43*keptCrest x S n) :=
  (miss_crestSum hx hn hd hu n).trans_le (miss_keptCrest_budget hx hn hd hu S n)

end FormalDerivativeCollatz.Coupling
