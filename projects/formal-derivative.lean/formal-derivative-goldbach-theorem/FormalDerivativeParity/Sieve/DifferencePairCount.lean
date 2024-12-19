import FormalDerivativeParity.Sieve.DifferencePairBound
import FormalDerivativeParity.Problems.AlmostAllEven
import Mathlib.Tactic

/-!
# 差对计数的统一上界

把 `siftedSum` 与真实的窗口素数差对计数 `D_X(h)` 接起来：

* `siftedSum_eq_card_coprime`：筛后样本数等于区间内与 `P(z)` 互素的 `n (n+h)` 个数；
* `diffCount_le_siftedSum`：每个素数对 `(p, q)`（`p - q = h`）都给出一个
  与 `P(z)` 互素的样本 `q (q + h)`，且 `q ↦ q (q + h)` 单射；
* `diffCount_le_of_sieve`：合并得

      D_X(h) ≤ (窗口长度) / G + 2 z^12.

这是**无条件**定理，`G = Σ_{d | P(z), d ≤ z} g(d)` 是显式有限和。

**定位**：本模块属于经典解析数论对照，不在 `F₁`–形式导数主线上。它回答
“一个大区间里有多少偶数可表示”，不回答“事先指定的单个 `N` 是否可表示”；
拿掉形式导数整条论证原样成立。主线的停点仍是 `2 G_N'(0) = G_N(1) − G_N(-1)`
读出权重但未证明为正（见 `Problems` 下的奇偶正性接口）。

把 `G` 换成 `≫ (log z)² / B(h)` 的初等下界（两个受限调和和 + 局部几何级数）、
再对这族差对求和取二阶矩、接 `Problems/AlmostAllEven` 的条件性正比例定理，
是一条已记录的纸面路线；它**不在**本包交付范围内。
-/

namespace FormalDerivativeParity

open Finset
open scoped BigOperators

/-- `siftedSum` 等于区间内与 `P(z)` 互素的样本个数。 -/
theorem siftedSum_eq_card_coprime (h A B z : ℕ) :
    (diffSieve h A B z).siftedSum
      = (((Finset.Icc A B).filter
          (fun n => Nat.Coprime (sieveModulus z) (n * (n + h)))).card : ℝ) := by
  classical
  rw [BoundingSieve.siftedSum]
  simp only [diffSieve]
  rw [Finset.sum_image (fun x _ y _ hxy => mul_add_inj hxy)]
  rw [Finset.card_filter]
  push_cast
  rfl

/-- 窗口素数对到互素样本的单射上界。 -/
theorem diffCount_le_card_coprime {X h z : ℕ} (hA : z < (X + 1) / 2) :
    (diffCount X (h : ℤ) : ℝ)
      ≤ (((Finset.Icc ((X + 1) / 2) (X - h)).filter
          (fun n => Nat.Coprime (sieveModulus z) (n * (n + h)))).card : ℝ) := by
  classical
  -- 第一步：素数对注入到 `q ∈ [A, X - h]` 且 `q`、`q + h` 都素
  have h1nat : diffCount X (h : ℤ)
      ≤ ((Finset.Icc ((X + 1) / 2) (X - h)).filter
          (fun q => Nat.Prime q ∧ Nat.Prime (q + h))).card := by
    rw [diffCount]
    refine Finset.card_le_card_of_injOn (fun z : ℕ × ℕ => z.2) ?_ ?_
    · rintro ⟨p, q⟩ hmem
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hmem ⊢
      obtain ⟨⟨hpW, hqW⟩, hdiff⟩ := hmem
      rw [dyadicPrimeWindow, Finset.mem_filter, Finset.mem_Icc] at hpW hqW
      obtain ⟨⟨hpA, hpX⟩, hpprime⟩ := hpW
      obtain ⟨⟨hqA, hqX⟩, hqprime⟩ := hqW
      have hpq : p = q + h := by
        have hcast : (p : ℤ) = (q : ℤ) + h := by omega
        omega
      exact ⟨Finset.mem_Icc.mpr ⟨hqA, by omega⟩, hqprime, hpq ▸ hpprime⟩
    · rintro ⟨p1, q1⟩ h1mem ⟨p2, q2⟩ h2mem heq
      simp only at heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at h1mem h2mem
      obtain ⟨-, hd1⟩ := h1mem
      obtain ⟨-, hd2⟩ := h2mem
      have hp1 : p1 = q1 + h := by
        have hcast : (p1 : ℤ) = (q1 : ℤ) + h := by omega
        omega
      have hp2 : p2 = q2 + h := by
        have hcast : (p2 : ℤ) = (q2 : ℤ) + h := by omega
        omega
      have hpq : p1 = p2 := by rw [hp1, hp2, heq]
      rw [hpq, heq]
  have h1 : (diffCount X (h : ℤ) : ℝ)
      ≤ (((Finset.Icc ((X + 1) / 2) (X - h)).filter
          (fun q => Nat.Prime q ∧ Nat.Prime (q + h))).card : ℝ) := by
    exact_mod_cast h1nat
  refine h1.trans ?_
  -- 第二步：再注入到互素样本
  have hsub : (Finset.Icc ((X + 1) / 2) (X - h)).filter
        (fun q => Nat.Prime q ∧ Nat.Prime (q + h))
      ⊆ (Finset.Icc ((X + 1) / 2) (X - h)).filter
          (fun n => Nat.Coprime (sieveModulus z) (n * (n + h))) := by
    intro q hq
    simp only [Finset.mem_filter] at hq ⊢
    obtain ⟨hqIcc, hqprime, hqhprime⟩ := hq
    obtain ⟨hqA, hqX⟩ := Finset.mem_Icc.mp hqIcc
    refine ⟨Finset.mem_Icc.mpr ⟨hqA, hqX⟩, ?_⟩
    rw [sieveModulus, Nat.coprime_prod_left_iff]
    intro p hp
    rw [mem_oddPrimesUpTo] at hp
    obtain ⟨hpz, hpprime, -⟩ := hp
    have hq_gt : z < q := by omega
    have hqh_gt : z < q + h := by omega
    rw [hpprime.coprime_iff_not_dvd]
    intro hdvd
    rcases hpprime.dvd_mul.mp hdvd with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hpprime hqprime).mp h
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hpprime hqhprime).mp h
      omega
  exact_mod_cast Finset.card_le_card hsub

/-- **统一差对上界**：`D_X(h) ≤ 窗口长度 / G + 2 z^12`。 -/
theorem diffCount_le_of_sieve {X h z : ℕ} (hz : 1 ≤ z) (hA : z < (X + 1) / 2) :
    (diffCount X (h : ℤ) : ℝ)
      ≤ ((X - h - (X + 1) / 2 + 1 : ℕ) : ℝ)
          / selbergG h ((X + 1) / 2) (X - h) z + 2 * (z : ℝ) ^ 12 := by
  calc (diffCount X (h : ℤ) : ℝ)
      ≤ (((Finset.Icc ((X + 1) / 2) (X - h)).filter
          (fun n => Nat.Coprime (sieveModulus z) (n * (n + h)))).card : ℝ) :=
        diffCount_le_card_coprime hA
    _ = (diffSieve h ((X + 1) / 2) (X - h) z).siftedSum :=
        (siftedSum_eq_card_coprime h ((X + 1) / 2) (X - h) z).symm
    _ ≤ ((X - h - (X + 1) / 2 + 1 : ℕ) : ℝ)
          / selbergG h ((X + 1) / 2) (X - h) z + 2 * (z : ℝ) ^ 12 :=
        siftedSum_le h ((X + 1) / 2) (X - h) z hz

end FormalDerivativeParity
