import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

import FormalDerivativeElementary.EulerMultiplicity
import FormalDerivative.Foundation.Factorization

/-!
# 幂障碍

`n` 是 `k` 次幂（`k > 0`）当且仅当全部 `v_p(n)` 被 `k` 整除；
由此可用单个素数上的赋值否定幂性（例如 `12` 不是平方数）。
-/

namespace FormalDerivativeElementary

open FormalDerivative

/-- 在正整数乘法对象上取幂，每一个 Euler 读数均被幂次整除。 -/
theorem dvd_eulerMultiplicity_of_pow {a b : NatPos} {k : ℕ} (h : a = b ^ k) (p : ℕ) :
    k ∣ eulerMultiplicity p a := by
  rw [eulerMultiplicity_eq_log]
  exact natPos_pow_factorization_dvd h p

/-- 正整数是 `k` 次幂当且仅当每个素数赋值都被 `k` 整除。 -/
theorem is_pow_iff_factorization_dvd {n k : ℕ} (hn : n ≠ 0) (hk : 0 < k) :
    (∃ m : ℕ, n = m ^ k) ↔ ∀ p : ℕ, k ∣ n.factorization p := by
  constructor
  · rintro ⟨m, hm⟩ p
    have hm0 : m ≠ 0 := by rintro rfl; exact hn (hm.trans (zero_pow hk.ne'))
    let a : NatPos := ⟨n, hn⟩
    let b : NatPos := ⟨m, hm0⟩
    have hpow : a = b ^ k := Subtype.ext (hm.trans (NatPos.val_pow b k).symm)
    have hd := dvd_eulerMultiplicity_of_pow hpow p
    rwa [eulerMultiplicity_eq_log] at hd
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
  have hd := (is_pow_iff_factorization_dvd (by decide : 12 ≠ 0) (by decide : 0 < 2)).mp
    ⟨m, hm.symm⟩ 3
  have hv : (12 : ℕ).factorization 3 = 1 := by
    rw [show (12 : ℕ) = 4 * 3 by decide, Nat.factorization_mul (by decide) (by decide)]
    change (4 : ℕ).factorization 3 + (3 : ℕ).factorization 3 = 1
    rw [Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 4), Nat.prime_three.factorization]
    simp
  rw [hv] at hd
  exact (by decide : ¬ 2 ∣ 1) hd

end FormalDerivativeElementary
