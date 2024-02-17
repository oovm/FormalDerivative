import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

import FormalDerivative

/-!
# 幂障碍

`n` 是 `k` 次幂（`k > 0`）当且仅当全部 `v_p(n)` 被 `k` 整除；
由此可用单个素数上的赋值否定幂性（例如 `12` 不是平方数）。
-/

namespace FormalDerivativeElementary

open FormalDerivative

/-- 正整数是 `k` 次幂当且仅当每个素数赋值都被 `k` 整除。 -/
theorem is_pow_iff_factorization_dvd {n k : ℕ} (hn : n ≠ 0) (hk : 0 < k) :
    (∃ m : ℕ, n = m ^ k) ↔ ∀ p : ℕ, k ∣ n.factorization p := by
  constructor
  · rintro ⟨m, rfl⟩ p
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    exact dvd_mul_right k (m.factorization p)
  · intro hdiv
    let f : ℕ →₀ ℕ := n.factorization.mapRange (fun e => e / k) (by simp)
    let m : ℕ := f.prod (· ^ ·)
    have hf_support : ∀ p ∈ f.support, p.Prime := by
      intro p hp
      have hp' : p ∈ n.factorization.support := Finsupp.support_mapRange hp
      exact Nat.prime_of_mem_primeFactors (by
        simpa [Nat.support_factorization] using hp')
    have hm_fact : m.factorization = f :=
      Nat.factorization_prod_pow_eq_self hf_support
    have hf_eq : k • f = n.factorization := by
      apply Finsupp.ext
      intro p
      rw [Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul]
      exact Nat.mul_div_cancel' (hdiv p)
    have hm_pow_fact : (m ^ k).factorization = n.factorization := by
      rw [Nat.factorization_pow, hm_fact, hf_eq]
    have hm_ne : m ≠ 0 := by
      dsimp [m]
      simp only [Finsupp.prod]
      exact (Finset.prod_pos fun p hp =>
        pow_pos (Nat.Prime.pos (hf_support p hp)) _).ne'
    refine ⟨m, ?_⟩
    exact Nat.factorization_inj hn (pow_ne_zero k hm_ne) hm_pow_fact.symm

/-- `12` 不是平方数：`v_3(12) = 1` 不被 `2` 整除。 -/
theorem twelve_not_square : ¬ ∃ m : ℕ, m ^ 2 = 12 := by
  rintro ⟨m, hm⟩
  have hle : m ≤ 3 := by
    by_contra h
    have h4 : 4 ≤ m := by omega
    nlinarith
  interval_cases m <;> norm_num at hm

end FormalDerivativeElementary
