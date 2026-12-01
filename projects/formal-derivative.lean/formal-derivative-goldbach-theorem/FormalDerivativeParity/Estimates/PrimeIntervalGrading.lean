import Mathlib.Tactic

import FormalDerivativeParity.Grading.Omega

/-!
# 按素因子区间的导子与陈氏截断

对每个素数 `r` 取导子 `E_r[m] = v_r(m) [m]`；把区间 `R` 内的 `E_r` 相加，
得到只读该区间素因子重数的分级

    omegaOn R m = Σ_{p ∈ R} v_p(m)。

它把 `Ω` 按“小素因子 / 中等素因子 / 大素因子”拆开：全体相加才是 `Ω`。
本模块给出三件可直接使用的事实：

* `omegaOn` 在乘法上可加，且区间可逐段相加（筛法按 `r` 分组的代数底座）；
* 陈氏截断的最简一支：若 `m < y ^ 3` 且所有素因子都 `≥ y`，则 `Ω m ≤ 2`；
* 半素数 `r * q`（`r ≤ q` 素）中，满足 `p * p ≤ r * q` 的素因子 `p` 唯一，
  且等于较小的 `r`。这正是把半素数贡献按较小素因子无重复拆开的依据。
-/

namespace FormalDerivativeParity

/-- 区间导子读数：`R` 内素因子的重数之和。 -/
def omegaOn (R : Finset ℕ) (n : ℕ) : ℕ :=
  ∑ p ∈ R, n.factorization p

/-- 全体素因子上的区间读数就是 `Ω`。 -/
theorem omegaOn_primeFactors (n : ℕ) :
    omegaOn n.primeFactors n = omega n := by
  unfold omegaOn
  rw [omega_def, Finsupp.sum, ← Nat.support_factorization n]

/-- 区间读数在乘法上可加。 -/
theorem omegaOn_mul (R : Finset ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    omegaOn R (a * b) = omegaOn R a + omegaOn R b := by
  unfold omegaOn
  rw [Nat.factorization_mul ha hb]
  simp only [Finsupp.add_apply, Finset.sum_add_distrib]

/-- 不交并上的区间读数逐段相加。 -/
theorem omegaOn_union (R₁ R₂ : Finset ℕ) (h : Disjoint R₁ R₂) (n : ℕ) :
    omegaOn (R₁ ∪ R₂) n = omegaOn R₁ n + omegaOn R₂ n := by
  unfold omegaOn
  rw [Finset.sum_union h]

/-- 陈氏截断的最简一支：`m < y ^ 3` 且所有素因子都 `≥ y ≥ 2`，则 `Ω m ≤ 2`。 -/
theorem omega_le_two_of_lt_cube {y m : ℕ} (hy : 2 ≤ y) (hm : m ≠ 0)
    (hlt : m < y ^ 3)
    (hmin : ∀ p, p.Prime → p ∣ m → y ≤ p) :
    omega m ≤ 2 := by
  by_contra h
  have h3 : 3 ≤ omega m := by omega
  have hsum : omega m = ∑ p ∈ m.primeFactors, m.factorization p := by
    rw [omega_def, Finsupp.sum, ← Nat.support_factorization m]
  have hbound : y ^ (omega m) ≤ m := by
    conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hm]
    calc y ^ (omega m)
        = ∏ p ∈ m.primeFactors, y ^ (m.factorization p) := by
          rw [hsum, Finset.prod_pow_eq_pow_sum]
      _ ≤ ∏ p ∈ m.primeFactors, p ^ (m.factorization p) := by
          refine Finset.prod_le_prod ?_
          intro p hp
          exact pow_le_pow_left₀ (Nat.zero_le y)
            (hmin p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))
            (m.factorization p)
  have hy3 : y ^ 3 ≤ y ^ (omega m) := pow_le_pow_right₀ (by omega) h3
  exact absurd hlt (not_lt_of_ge (hy3.trans hbound))

/-- 半素数 `r * q`（`r ≤ q` 素）中满足 `p * p ≤ r * q` 的素因子唯一。 -/
theorem semiprime_small_factor_unique {r q p : ℕ} (hr : r.Prime) (hq : q.Prime)
    (hrq : r ≤ q) (hp : p.Prime) (hpq : p ∣ r * q) (hpsq : p * p ≤ r * q) :
    p = r := by
  rcases (hp.dvd_mul).mp hpq with hpr | hpq'
  · exact (Nat.prime_dvd_prime_iff_eq hp hr).mp hpr
  · have hpq_eq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq'
    rw [hpq_eq] at hpsq ⊢
    have hle : q ≤ r := by
      exact Nat.le_of_mul_le_mul_right (by simpa [pow_two] using hpsq) hq.pos
    exact (le_antisymm hrq hle).symm

end FormalDerivativeParity
