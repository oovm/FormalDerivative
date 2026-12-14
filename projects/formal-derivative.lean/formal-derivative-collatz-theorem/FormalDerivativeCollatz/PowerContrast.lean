import FormalDerivativeCollatz.MarkedPrefix
import FormalDerivativeCollatz.PowerSchedule

/-! 实处收敛，且每一个有限前缀各有正奇数实现，仍不能换成同一个
正整数实现全部前缀。这里的对照不是常指数序列，偏导只有多项式增长。 -/

namespace FormalDerivativeCollatz

open Finset Function
set_option autoImplicit false
set_option maxHeartbeats 700000

theorem positive_prefix_realized {a : ℕ → ℕ} (ha : ∀ i, 0 < a i) (r : ℕ) :
    ∃ n : ℕ, Odd n ∧ Realizes (branchBlock a 0 r) n := by
  have hp (k i : ℕ) : ∀ b ∈ branchBlock a i k, 0 < b := by
    induction k generalizing i with
    | zero => simp [branchBlock]
    | succ k ih =>
      rw [branchBlock,List.forall_mem_cons]
      exact ⟨ha i,ih (i+1)⟩
  cases r with
  | zero => exact ⟨1,by decide,trivial⟩
  | succ r =>
    obtain ⟨n,_,ho,hh⟩ := realizes_class (w := branchBlock a 0 (r+1))
      (by simp [branchBlock]) (hp _ _)
    exact ⟨n,ho,(hh n).mpr (Nat.ModEq.refl _)⟩

theorem power_schedule_contrast :
    ∃ a : ℕ → ℕ, (∀ i, a i = 1 ∨ a i = 2) ∧
      Summable (fun r => (prefixSlope a r)⁻¹) ∧
      (∀ i : ℕ, prefixSlope a i ≤ 2 * ((i : ℝ) + 1) ^ (129/128 : ℝ)) ∧
      (∀ r, ∃ n : ℕ, Odd n ∧ Realizes (branchBlock a 0 r) n) ∧
      (∀ n : ℕ, 0 < n → ∃ r, ¬ Realizes (branchBlock a 0 r) n) := by
  obtain ⟨a,ha,hs,hu⟩ := summable_power_schedule
    (by norm_num : (1:ℝ) < 129/128) (by norm_num)
  have hp (i : ℕ) : 0 < a i := by rcases ha i with h|h <;> omega
  have hq : (31:ℝ) ^ (129/128 : ℝ) < 32 := by
    by_contra! he
    have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 32) he 128
    rw [← Real.rpow_mul_natCast (by norm_num),
      show (129/128 : ℝ) * (↑(128:ℕ) : ℝ) = (↑(129:ℕ) : ℝ) by norm_num,
      Real.rpow_natCast] at hpow
    norm_num at hpow
  refine ⟨a,ha,hs,hu,positive_prefix_realized hp,fun n hn => ?_⟩
  exact not_forall.mp (fun hf =>
    no_slow_summable_start hp hs (by norm_num) hq (by norm_num) hu n hn
      ((commonStart_iff_every_prefix hp n).mpr hf))

end FormalDerivativeCollatz
