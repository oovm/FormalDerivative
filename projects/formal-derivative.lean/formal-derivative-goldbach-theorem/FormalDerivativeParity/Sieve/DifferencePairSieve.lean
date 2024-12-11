import FormalDerivativeParity.Sieve.DifferenceRoots
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Tactic

/-!
# 固定差对的 Selberg 筛：样本、局部密度与余项

对参数 `h A B z`，本模块建立样本

    𝒜 = { n (n + h) | A ≤ n ≤ B },   单位权，

筛去奇素数 `p ≤ z` 的倍数（即保留与 `P(z) = ∏_{3 ≤ p ≤ z} p` 互素的样本），
局部密度取 `ν(p) = ρ_h(p) / p`，其中 `ρ_h(p)` 是 `x (x + h) ≡ 0 (mod p)` 的根数
（`p ∤ h` 时 `2`，`p ∣ h` 时 `1`）。

于是 Mathlib `BoundingSieve` 接口里的 `d ∣ k`（`k` 是样本值）恰好是 `d ∣ n (n + h)`，
权重为原像个数（`n ↦ n (n + h)` 在 `ℕ` 上单射，故全为 `1`）。

本模块交付：

* `diffSieve`：上述 `BoundingSieve` 实例；
* `diffSieve_rem_le`：余项估计 `|R_d| ≤ ρ_h(d)`，直接由整数区间计数
  `card_dvd_mul_add_sub_le` 得到，**不需要**素数分布或模数平均。

主项与筛权的构造在后续模块。
-/

namespace FormalDerivativeParity

open Finset
open scoped BigOperators ArithmeticFunction.Moebius

set_option linter.style.haveILetI false

/-- 参与筛法的素数：奇素数 `p ≤ z`。 -/
def oddPrimesUpTo (z : ℕ) : Finset ℕ :=
  (Finset.range (z + 1)).filter (fun p => p.Prime ∧ p ≠ 2)

theorem mem_oddPrimesUpTo {z p : ℕ} :
    p ∈ oddPrimesUpTo z ↔ p ≤ z ∧ p.Prime ∧ p ≠ 2 := by
  rw [oddPrimesUpTo, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by omega, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by omega, h2, h3⟩

/-- 筛模数 `P(z) = ∏_{3 ≤ p ≤ z} p`（平方自由）。 -/
def sieveModulus (z : ℕ) : ℕ := ∏ p ∈ oddPrimesUpTo z, p

theorem sieveModulus_pos (z : ℕ) : 0 < sieveModulus z := by
  rw [sieveModulus]
  exact Finset.prod_pos (fun p hp => (mem_oddPrimesUpTo.mp hp).2.1.pos)

theorem sieveModulus_ne_zero (z : ℕ) : sieveModulus z ≠ 0 :=
  (sieveModulus_pos z).ne'

theorem primeFactors_sieveModulus (z : ℕ) :
    (sieveModulus z).primeFactors = oddPrimesUpTo z :=
  Nat.primeFactors_prod (s := oddPrimesUpTo z)
    (fun p hp => (mem_oddPrimesUpTo.mp hp).2.1)

theorem sieveModulus_squarefree (z : ℕ) : Squarefree (sieveModulus z) := by
  have hsq := Nat.squarefree_prod_primeFactors (∏ p ∈ oddPrimesUpTo z, p)
  rw [Nat.primeFactors_prod (s := oddPrimesUpTo z)
    (fun p hp => (mem_oddPrimesUpTo.mp hp).2.1)] at hsq
  exact hsq

/-- 素数模的根数：`ρ_h(p) = 1`（`p ∣ h`）或 `2`（`p ∤ h`）。 -/
theorem pairRho_prime {p h : ℕ} (hp : p.Prime) :
    pairRho h p = if p ∣ h then 1 else 2 := by
  rw [pairRho, hp.primeFactors, Finset.prod_singleton]

theorem pairRho_pos (h d : ℕ) : 0 < pairRho h d := by
  rw [pairRho]
  refine Finset.prod_pos (fun p _ => ?_)
  split_ifs <;> omega

/-- 局部密度函数 `n ↦ ∏_{p | n} ρ_h(p)/p`，作为乘性算术函数。 -/
noncomputable def pairNu (h : ℕ) : ArithmeticFunction ℝ :=
  ArithmeticFunction.prodPrimeFactors (fun p => (pairRho h p : ℝ) / p)

theorem pairNu_apply {h n : ℕ} (hn : n ≠ 0) :
    pairNu h n = ∏ p ∈ n.primeFactors, (pairRho h p : ℝ) / p := by
  rw [pairNu, ArithmeticFunction.prodPrimeFactors_apply hn]

theorem pairNu_isMultiplicative (h : ℕ) : ArithmeticFunction.IsMultiplicative (pairNu h) :=
  ArithmeticFunction.IsMultiplicative.prodPrimeFactors _

theorem pairNu_apply_prime {h p : ℕ} (hp : p.Prime) :
    pairNu h p = (pairRho h p : ℝ) / p := by
  rw [pairNu_apply hp.ne_zero, hp.primeFactors, Finset.prod_singleton]

/-- 平方自由 `d` 上的局部密度恰为 `ρ_h(d)/d`。 -/
theorem pairNu_eq_div {h d : ℕ} (hd : d ≠ 0) (hsf : Squarefree d) :
    pairNu h d = (pairRho h d : ℝ) / d := by
  have hnum : (∏ p ∈ d.primeFactors, (pairRho h p : ℝ))
      = ∏ p ∈ d.primeFactors, ((if p ∣ h then 1 else 2 : ℕ) : ℝ) := by
    refine Finset.prod_congr rfl (fun p hp => ?_)
    rw [pairRho_prime (Nat.prime_of_mem_primeFactors hp)]
  have hden : (∏ p ∈ d.primeFactors, (p : ℝ)) = (d : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsf]
  rw [pairNu_apply hd, Finset.prod_div_distrib, hnum, hden]
  congr 1
  rw [pairRho, Nat.cast_prod]

/-- `n ↦ n (n + h)` 在 `ℕ` 上单射。 -/
theorem mul_add_inj {h : ℕ} : Function.Injective (fun n : ℕ => n * (n + h)) := by
  intro a b hab
  have h1 : (a : ℤ) * ((a : ℤ) + h) = (b : ℤ) * ((b : ℤ) + h) := by exact_mod_cast hab
  have hfac : ((a : ℤ) - b) * ((a : ℤ) + (b : ℤ) + h) = 0 := by linear_combination h1
  rcases mul_eq_zero.mp hfac with h2 | h2
  · omega
  · have h3 : (0 : ℤ) ≤ (a : ℤ) + b + h := by positivity
    omega

/-- 差对筛的样本：`n (n + h)`（`A ≤ n ≤ B`）的像，单位权。

接口中的 `d ∣ k` 因此正是 `d ∣ n (n + h)`。 -/
noncomputable def diffSieve (h A B z : ℕ) : BoundingSieve where
  support := (Finset.Icc A B).image (fun n => n * (n + h))
  prodPrimes := sieveModulus z
  prodPrimes_squarefree := sieveModulus_squarefree z
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := ((B - A + 1 : ℕ) : ℝ)
  nu := pairNu h
  nu_mult := pairNu_isMultiplicative h
  nu_pos_of_prime := by
    intro p hp hpdiv
    have hmem : p ∈ oddPrimesUpTo z := by
      rw [← primeFactors_sieveModulus z]
      exact Nat.mem_primeFactors.mpr ⟨hp, hpdiv, sieveModulus_ne_zero z⟩
    obtain ⟨-, hpprime, hpne⟩ := mem_oddPrimesUpTo.mp hmem
    rw [pairNu_apply_prime hpprime, pairRho_prime hpprime]
    have hp3 : 3 ≤ p := by
      have := hpprime.two_le
      omega
    split_ifs <;> positivity
  nu_lt_one_of_prime := by
    intro p hp hpdiv
    have hmem : p ∈ oddPrimesUpTo z := by
      rw [← primeFactors_sieveModulus z]
      exact Nat.mem_primeFactors.mpr ⟨hp, hpdiv, sieveModulus_ne_zero z⟩
    obtain ⟨-, hpprime, hpne⟩ := mem_oddPrimesUpTo.mp hmem
    rw [pairNu_apply_prime hpprime, pairRho_prime hpprime]
    have hp3 : 3 ≤ p := by
      have := hpprime.two_le
      omega
    have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    split_ifs
    · rw [Nat.cast_one, div_lt_one hpR]
      exact_mod_cast hpprime.one_lt
    · rw [div_lt_one hpR]
      have h2 : (2 : ℕ) < p := by omega
      exact_mod_cast h2

/-- 样本权之和等于区间长度。 -/
theorem diffSieve_multSum_eq (h A B z d : ℕ) :
    (diffSieve h A B z).multSum d
      = (((Finset.Icc A B).filter (fun n => d ∣ n * (n + h))).card : ℝ) := by
  rw [BoundingSieve.multSum]
  simp only [diffSieve]
  rw [Finset.sum_image (fun x _ y _ hxy => mul_add_inj hxy)]
  rw [Finset.card_filter]
  push_cast
  rfl

/-- **筛法余项**：对 `d ∣ P(z)`，`|R_d| ≤ ρ_h(d)`。 -/
theorem diffSieve_rem_le {h A B z d : ℕ} (hdP : d ∣ sieveModulus z) :
    |(diffSieve h A B z).rem d| ≤ (pairRho h d : ℝ) := by
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero (sieveModulus_ne_zero z) hdP
  have hpos : 0 < d := Nat.pos_of_ne_zero hd0
  have hsf : Squarefree d := Squarefree.squarefree_of_dvd hdP (sieveModulus_squarefree z)
  have hmain := card_dvd_mul_add_sub_le (h := h) (d := d) (A := A) (B := B) hpos hsf
  have hms := diffSieve_multSum_eq h A B z d
  have hnu : (diffSieve h A B z).nu d = (pairRho h d : ℝ) / d := pairNu_eq_div hd0 hsf
  have htM : (diffSieve h A B z).totalMass = ((B - A + 1 : ℕ) : ℝ) := rfl
  rw [BoundingSieve.rem, hms, hnu, htM]
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hpos
  have hkey : ((B - A + 1 : ℕ) : ℝ) * (pairRho h d : ℝ) / (d : ℝ)
      = (pairRho h d : ℝ) / (d : ℝ) * ((B - A + 1 : ℕ) : ℝ) := by
    field_simp
  rw [hkey] at hmain
  exact hmain

end FormalDerivativeParity
