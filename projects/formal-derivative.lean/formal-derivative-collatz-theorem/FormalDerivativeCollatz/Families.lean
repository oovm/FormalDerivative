import FormalDerivativeCollatz.Marked
import FormalDerivativeCollatz.Realization
import FormalDerivativeCollatz.Descent

/-!
# 一对结果：可证明下降的分支族与任意久不下降的分支族

本文件交付用户指导里的核心对照：

1. **几何下降族**：词 `w_r = (2, …, 2)`（`r` 个 2）。净扩张因子
   `2^{S_r} / 3^r = 4^r / 3^r > 1`（形式导数读数 `3^r / 2^{S_r} = (3/4)^r < 1`），
   加一重数权 `B = 4^r - 3^r`。由下降判据 `(4^r - 3^r) n > B` 得阈值 `n > 1`：
   实现类中除 `n = 1` 外全部下降。
2. **任意久不下降族**：取 `n = 2^{r+1} - 1`，前 `r` 个指数全为 `1`。
   形式导数读数 `3^r / 2^r > 1`，且直接验证每步 `v₂(3n_i+1) = 1`。

两者的形式导数都在 `Marked` 中算出：第一族（`replicate r 2`）
`(markedForm w).c = (3/4)^r`，第二族（`replicate r 1`）`(markedForm w).c = (3/2)^r`。
给定分支词，形式数据足以写出合法起点应满足的同余式（模 `2^{S_r+1}` 的某个奇剩余类）；
判断某个具体起点是否满足它，是独立的算术步骤。导数只给出收缩/扩张率与 `B`，
真正判断整类下降还需要这一步整除信息：

* 下降族用 `realizes_class`（同余算术）确定实现类，再用 `B` 给出阈值；
* 不降族不用整类同余定理，而是对每个 `n_i = 3^i 2^{r+1-i} - 1` 直接验证
  `v₂(3n_i + 1) = 1`，整除信息逐步骤进入。

`no_uniform_descent_bound` 只排除「恰好 `r` 步」的统一长度；更强的前缀形式由
`no_descending_prefix_same_witness` 给出：同一个 `n = 2^{r+1} - 1`
对每个 `1 ≤ k ≤ r` 都严格上升，没有任何下降前缀。
这些见证在 `ℤ₂` 中趋于 `-1`，而 `-1` 在加速奇数映射下固定；
2-adic 极限存在但不是正整数，普通紧致性因此不足以回答原问题。
-/

namespace FormalDerivativeCollatz

/-! ## 全 2 词：收缩率与加一重数权 -/

/-- 全 2 词的加一重数权：`B = Σ_j 3^{r-1-j} 4^j = 4^r - 3^r`。 -/
theorem weight_replicate_two (r : ℕ) :
    weight (List.replicate r 2) = 4 ^ r - 3 ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [List.replicate_succ, weight_cons, ih, List.length_replicate]
      have h3le : 3 ^ r ≤ 4 ^ r := Nat.pow_le_pow_left (by norm_num) r
      have h3le' : 3 ^ (r + 1) ≤ 4 ^ (r + 1) :=
        Nat.pow_le_pow_left (by norm_num) (r + 1)
      zify [h3le, h3le']
      push_cast
      ring

/-- 全 2 词的形式导数第一读数：`(3/4)^r < 1`。 -/
theorem markedForm_c_replicate_two (r : ℕ) :
    (markedForm (List.replicate r 2)).c = ((3 : ℚ) / 4) ^ r := by
  rw [markedForm_c]
  have hsum : (List.replicate r 2).sum = 2 * r := by
    simp [List.sum_replicate, Nat.mul_comm]
  rw [List.length_replicate, hsum]
  have hpow : (2 : ℚ) ^ (2 * r) = 4 ^ r := by
    rw [pow_mul]
    norm_num
  rw [hpow, div_pow]

/-- 全 1 词的形式导数第一读数：`(3/2)^r > 1`。 -/
theorem markedForm_c_replicate_one (r : ℕ) :
    (markedForm (List.replicate r 1)).c = ((3 : ℚ) / 2) ^ r := by
  rw [markedForm_c]
  have hsum : (List.replicate r 1).sum = r := by
    simp [List.sum_replicate]
  rw [List.length_replicate, hsum, div_pow]

/-- 两步例子：`(1, 3)` 与 `(3, 1)` 的第一读数同为 `9/16`，
但加一重数权分别为 `5` 与 `11`。导数读数相同而 `B` 不同，
正说明只记总收缩率会丢掉影响下降判据的位置信息。 -/
theorem two_step_readings :
    (markedForm [1, 3]).c = (9 : ℚ) / 16 ∧
      (markedForm [3, 1]).c = (9 : ℚ) / 16 ∧
      weight [1, 3] = 5 ∧ weight [3, 1] = 11 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [markedForm_c, weight]

/-! ## 几何下降族 -/

/-- 几何下降族：对每个 `r ≥ 1`，存在模 `2^{2r+1}` 的一个奇剩余类，
类中所有 `n > 1` 沿 `(2, …, 2)` 下降。

这里同时用到了三样东西：`realizes_class` 给出的实现类（独立整除信息）、
形式导数读数 `(3/4)^r`（收缩率）、以及 `B = 4^r - 3^r`（加一位置数据）。
形式导数本身只说「缩」，说不出「从哪个起点缩」。 -/
theorem geometric_family_descends (r : ℕ) (hr : 1 ≤ r) :
    ∃ c : ℕ, c < 2 ^ (2 * r + 1) ∧ Odd c ∧
      ∀ n : ℕ, n ≡ c [MOD 2 ^ (2 * r + 1)] → 1 < n →
        iterate (List.replicate r 2) n < n := by
  have hne : List.replicate r 2 ≠ [] := by
    intro h
    have := congrArg List.length h
    simp at this
    omega
  have hpos : ∀ a ∈ List.replicate r 2, 0 < a := by
    intro a ha
    have h2 : a = 2 := List.eq_of_mem_replicate ha
    omega
  obtain ⟨c, hlt, hodd, hclass⟩ := realizes_class (w := List.replicate r 2) hne hpos
  have hsum : (List.replicate r 2).sum = 2 * r := by
    simp [List.sum_replicate, Nat.mul_comm]
  have hlen : (List.replicate r 2).length = r := List.length_replicate
  refine ⟨c, ?_, hodd, ?_⟩
  · simpa [hsum] using hlt
  · intro n hn hgt
    have hreal : Realizes (List.replicate r 2) n := by
      apply (hclass n).mpr
      simpa [hsum] using hn
    have hpow : 3 ^ (List.replicate r 2).length < 2 ^ (List.replicate r 2).sum := by
      rw [hlen, hsum]
      have hltpow : 3 ^ r < 4 ^ r :=
        Nat.pow_lt_pow_left (by norm_num : 3 < 4) (by omega : r ≠ 0)
      have h4 : 4 ^ r = 2 ^ (2 * r) := by
        rw [pow_mul]
        norm_num
      rwa [← h4]
    apply iterate_lt_of_pow_gt hreal hpow
    rw [weight_replicate_two r, hlen, hsum]
    have h4 : 2 ^ (2 * r) = 4 ^ r := by
      rw [pow_mul]
      norm_num
    rw [h4]
    have hfac : 0 < 4 ^ r - 3 ^ r :=
      Nat.sub_pos_of_lt (Nat.pow_lt_pow_left (by norm_num : 3 < 4) (by omega : r ≠ 0))
    calc 4 ^ r - 3 ^ r = (4 ^ r - 3 ^ r) * 1 := (mul_one _).symm
      _ < (4 ^ r - 3 ^ r) * n := Nat.mul_lt_mul_of_pos_left hgt hfac

/-! ## 任意久不下降族 -/

/-- `2^k - 1` 在 `k > 0` 时为奇数。 -/
theorem odd_two_pow_sub_one {k : ℕ} (hk : 0 < k) : Odd (2 ^ k - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [pow_succ]
  have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
  refine ⟨2 ^ j - 1, by omega⟩

/-- `3^i · 2^k - 1` 在 `k > 0` 时为奇数。 -/
theorem odd_three_pow_two_pow_sub_one (i k : ℕ) (hk : 0 < k) :
    Odd (3 ^ i * 2 ^ k - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [pow_succ]
  set A : ℕ := 3 ^ i * 2 ^ j with hA
  have hApos : 0 < A := by positivity
  have h2 : 3 ^ i * (2 ^ j * 2) = 2 * A := by
    rw [hA]
    ring
  rw [h2]
  exact ⟨A - 1, by omega⟩

/-- 形如 `3^i · 2^k - 1`（`k ≥ 2`）的奇数，其下一步恰为一次除 2：

    (3 · n + 1) / 2 = 3^{i+1} · 2^{k-1} - 1。

这里 `v₂(3n + 1) = 1` 是直接算出来的，不经过任何同余类定理；
这正是「不降族」使用的独立整除信息。 -/
theorem collatz_one_step_of_shift (i k : ℕ) (hk : 2 ≤ k) :
    Realizes [1] (3 ^ i * 2 ^ k - 1) ∧
      (3 * (3 ^ i * 2 ^ k - 1) + 1) / 2 = 3 ^ (i + 1) * 2 ^ (k - 1) - 1 := by
  have hk1 : 1 ≤ k - 1 := by omega
  have h2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
    calc 2 ^ k = 2 ^ ((k - 1) + 1) := by
          rw [Nat.sub_add_cancel (show 1 ≤ k by omega)]
      _ = 2 ^ (k - 1) * 2 := pow_succ _ _
      _ = 2 * 2 ^ (k - 1) := by rw [mul_comm]
  set A : ℕ := 3 ^ i * 2 ^ (k - 1) with hA
  have hApos : 0 < A := by positivity
  have hn : 3 ^ i * 2 ^ k - 1 = 2 * A - 1 := by
    rw [h2, hA]
    ring
  have h3A : 3 * A = 3 ^ (i + 1) * 2 ^ (k - 1) := by
    rw [hA, pow_succ]
    ring_nf
  have h3n : 3 * (3 ^ i * 2 ^ k - 1) + 1 =
      2 * (3 ^ (i + 1) * 2 ^ (k - 1) - 1) := by
    rw [hn]
    have hmid : 3 * (2 * A - 1) + 1 = 2 * (3 * A - 1) := by omega
    rw [hmid, h3A]
  have hquot : (3 * (3 ^ i * 2 ^ k - 1) + 1) / 2 =
      3 ^ (i + 1) * 2 ^ (k - 1) - 1 := by
    rw [h3n]
    exact Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)
  refine ⟨?_, hquot⟩
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨3 ^ (i + 1) * 2 ^ (k - 1) - 1, h3n⟩
  · have hodd : Odd (3 ^ (i + 1) * 2 ^ (k - 1) - 1) :=
      odd_three_pow_two_pow_sub_one (i + 1) (k - 1) hk1
    simpa [hquot] using hodd
  · trivial

/-- 从 `3^i · 2^k - 1` 出发，连续 `j` 次「除一次 2」（`j < k`）的实现与终点公式：

    n_j = 3^{i+j} · 2^{k-j} - 1。

`j < k` 是必要的：若 `j = k`，最后一步的 `v₂` 会大于 `1`，
指数词就不止是全 1。 -/
theorem realizes_replicate_one_aux (j i k : ℕ) (hjk : j < k) :
    Realizes (List.replicate j 1) (3 ^ i * 2 ^ k - 1) ∧
      iterate (List.replicate j 1) (3 ^ i * 2 ^ k - 1) =
        3 ^ (i + j) * 2 ^ (k - j) - 1 := by
  induction j generalizing i k with
  | zero =>
      constructor
      · exact realizes_nil _
      · simp
  | succ j ih =>
      have hk2 : 2 ≤ k := by omega
      have hjk' : j < k - 1 := by omega
      obtain ⟨hreal1, hquot⟩ := collatz_one_step_of_shift i k hk2
      have ih' := ih (i + 1) (k - 1) hjk'
      have hq : (3 * (3 ^ i * 2 ^ k - 1) + 1) / 2 ^ 1 =
          3 ^ (i + 1) * 2 ^ (k - 1) - 1 := by
        simpa using hquot
      rw [List.replicate_succ]
      constructor
      · refine ⟨?_, ?_, ?_⟩
        · exact hreal1.1
        · exact hreal1.2.1
        · rw [hq]
          exact ih'.1
      · rw [iterate_cons, hq, ih'.2]
        rw [show i + 1 + j = i + (j + 1) by omega,
          show k - 1 - j = k - (j + 1) by omega]

/-- `2^m - 1` 在 `m ≥ 2` 时严格大于 `1`。 -/
theorem one_lt_two_pow_sub_one {m : ℕ} (hm : 2 ≤ m) : 1 < 2 ^ m - 1 := by
  have h4 : 4 ≤ 2 ^ m := by
    have h := Nat.pow_le_pow_right (by norm_num : 0 < 2) hm
    simpa using h
  omega

/-- 不降族：对每个 `r ≥ 1`，`n = 2^{r+1} - 1` 的前 `r` 个指数全为 `1`，
且经过这 `r` 步后仍严格大于自身。

形式导数读数在这里是 `(markedForm (replicate r 1)).c = (3/2)^r > 1`；
整除信息则逐步由 `collatz_one_step_of_shift` 提供。 -/
theorem long_ascent_family (r : ℕ) (hr : 1 ≤ r) :
    Odd (2 ^ (r + 1) - 1) ∧ 1 < 2 ^ (r + 1) - 1 ∧
      Realizes (List.replicate r 1) (2 ^ (r + 1) - 1) ∧
      2 ^ (r + 1) - 1 < iterate (List.replicate r 1) (2 ^ (r + 1) - 1) := by
  have haux := realizes_replicate_one_aux r 0 (r + 1) (by omega)
  have hodd : Odd (2 ^ (r + 1) - 1) := odd_two_pow_sub_one (by omega)
  have hgt1 : 1 < 2 ^ (r + 1) - 1 := one_lt_two_pow_sub_one (by omega)
  have hreal : Realizes (List.replicate r 1) (2 ^ (r + 1) - 1) := by
    simpa using haux.1
  have hiter : iterate (List.replicate r 1) (2 ^ (r + 1) - 1) = 2 * 3 ^ r - 1 := by
    have h := haux.2
    simp only [pow_zero, one_mul] at h
    rw [h]
    simp only [show 0 + r = r from by omega, show r + 1 - r = 1 from by omega, pow_one]
    rw [mul_comm (3 ^ r) 2]
  have hasc : 2 ^ (r + 1) - 1 < iterate (List.replicate r 1) (2 ^ (r + 1) - 1) := by
    rw [hiter]
    have hpow : 2 ^ (r + 1) < 2 * 3 ^ r := by
      have hlt : 2 ^ r < 3 ^ r :=
        Nat.pow_lt_pow_left (by norm_num : 2 < 3) (by omega : r ≠ 0)
      rw [pow_succ, mul_comm (2 ^ r) 2]
      exact Nat.mul_lt_mul_of_pos_left hlt (by norm_num : 0 < 2)
    omega
  exact ⟨hodd, hgt1, hreal, hasc⟩

/-- 同一个见证 `n₀ = 2^{r+1} - 1` 对所有前缀都严格上升。

对每个 `1 ≤ k ≤ r`，第 `k` 步的值是 `n_k = 3^k 2^{r+1-k} - 1`，
且该词确实被 `n₀` 实现。因此不仅第 `r` 步高于初值，
前 `r` 步中没有任何一步构成下降前缀。 -/
theorem same_witness_all_prefixes_ascend (r : ℕ) (hr : 1 ≤ r) :
    Odd (2 ^ (r + 1) - 1) ∧ 1 < 2 ^ (r + 1) - 1 ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ r →
        Realizes (List.replicate k 1) (2 ^ (r + 1) - 1) ∧
          iterate (List.replicate k 1) (2 ^ (r + 1) - 1) =
            3 ^ k * 2 ^ (r + 1 - k) - 1 ∧
          2 ^ (r + 1) - 1 < iterate (List.replicate k 1) (2 ^ (r + 1) - 1) := by
  refine ⟨odd_two_pow_sub_one (by omega), one_lt_two_pow_sub_one (by omega), ?_⟩
  intro k hk1 hkr
  have haux := realizes_replicate_one_aux k 0 (r + 1) (by omega)
  have hreal : Realizes (List.replicate k 1) (2 ^ (r + 1) - 1) := by
    simpa using haux.1
  have hiter : iterate (List.replicate k 1) (2 ^ (r + 1) - 1) =
      3 ^ k * 2 ^ (r + 1 - k) - 1 := by
    simpa using haux.2
  refine ⟨hreal, hiter, ?_⟩
  rw [hiter]
  have hltpow : 2 ^ k < 3 ^ k :=
    Nat.pow_lt_pow_left (by norm_num : 2 < 3) (by omega : k ≠ 0)
  have hmul : 2 ^ k * 2 ^ (r + 1 - k) < 3 ^ k * 2 ^ (r + 1 - k) :=
    Nat.mul_lt_mul_of_pos_right hltpow (Nat.two_pow_pos (r + 1 - k))
  have hpow : 2 ^ (r + 1) = 2 ^ k * 2 ^ (r + 1 - k) := by
    rw [← pow_add]
    congr 1
    omega
  have hlt : 2 ^ (r + 1) < 3 ^ k * 2 ^ (r + 1 - k) := by
    rw [hpow]
    exact hmul
  have hle : 1 ≤ 2 ^ (r + 1) := by
    have hpos : 0 < 2 ^ (r + 1) := Nat.two_pow_pos _
    omega
  exact Nat.sub_lt_sub_right hle hlt

/-- 同一个见证没有任何下降前缀：对每个 `1 ≤ k ≤ r`，第 `k` 步都高于初值。

这是比「固定步数 `r` 不存在」更强的量词形式：见证不随前缀长度改变。 -/
theorem no_descending_prefix_same_witness (r : ℕ) (hr : 1 ≤ r) :
    ∃ n : ℕ, Odd n ∧ 1 < n ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ r → n < iterate (List.replicate k 1) n := by
  obtain ⟨hodd, hgt1, hall⟩ := same_witness_all_prefixes_ascend r hr
  exact ⟨2 ^ (r + 1) - 1, hodd, hgt1, fun k hk1 hkr => (hall k hk1 hkr).2.2⟩

/-! ## 固定步数不存在 -/

/-- 在固定步数 `r` 内存在某个实现词使轨道下降。 -/
def DescendsWithin (r n : ℕ) : Prop :=
  ∃ w : List ℕ, w.length = r ∧ Realizes w n ∧ iterate w n < n

/-- 同一奇数起点的实现词由每一步的 `v₂` 唯一确定。

若两个指数都使同一个 `X = 3n + 1` 可除且商为奇数，则指数相等：
较大的指数会让商多带一个因子 2，与奇数性矛盾。 -/
theorem pow_div_odd_unique {X a b : ℕ}
    (hda : 2 ^ a ∣ X) (hdb : 2 ^ b ∣ X)
    (hoa : Odd (X / 2 ^ a)) (hob : Odd (X / 2 ^ b)) : a = b := by
  by_contra hab
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · obtain ⟨q, hq⟩ := hdb
    have hX : X = 2 ^ a * (2 ^ (b - a) * q) := by
      calc X = 2 ^ b * q := hq
        _ = 2 ^ (a + (b - a)) * q := by rw [Nat.add_sub_cancel' (le_of_lt hlt)]
        _ = 2 ^ a * 2 ^ (b - a) * q := by rw [pow_add]
        _ = 2 ^ a * (2 ^ (b - a) * q) := by ring
    have hdiv : X / 2 ^ a = 2 ^ (b - a) * q := by
      rw [hX]
      exact Nat.mul_div_cancel_left _ (Nat.two_pow_pos a)
    have heven : Even (2 ^ (b - a) * q) := by
      rw [even_iff_two_dvd]
      have h2 : 2 ∣ 2 ^ (b - a) := by
        obtain ⟨c, hc⟩ : ∃ c, b - a = c + 1 := ⟨b - a - 1, by omega⟩
        rw [hc, pow_succ]
        exact ⟨2 ^ c, by ring⟩
      exact Dvd.dvd.mul_right h2 q
    rw [hdiv] at hoa
    exact Nat.not_odd_iff_even.mpr heven hoa
  · obtain ⟨q, hq⟩ := hda
    have hX : X = 2 ^ b * (2 ^ (a - b) * q) := by
      calc X = 2 ^ a * q := hq
        _ = 2 ^ (b + (a - b)) * q := by rw [Nat.add_sub_cancel' (le_of_lt hlt)]
        _ = 2 ^ b * 2 ^ (a - b) * q := by rw [pow_add]
        _ = 2 ^ b * (2 ^ (a - b) * q) := by ring
    have hdiv : X / 2 ^ b = 2 ^ (a - b) * q := by
      rw [hX]
      exact Nat.mul_div_cancel_left _ (Nat.two_pow_pos b)
    have heven : Even (2 ^ (a - b) * q) := by
      rw [even_iff_two_dvd]
      have h2 : 2 ∣ 2 ^ (a - b) := by
        obtain ⟨c, hc⟩ : ∃ c, a - b = c + 1 := ⟨a - b - 1, by omega⟩
        rw [hc, pow_succ]
        exact ⟨2 ^ c, by ring⟩
      exact Dvd.dvd.mul_right h2 q
    rw [hdiv] at hob
    exact Nat.not_odd_iff_even.mpr heven hob

/-- 同一奇数起点的等长实现词相同。 -/
theorem realizes_word_unique_of_odd :
    ∀ (w w' : List ℕ) (n : ℕ), Odd n → Realizes w n → Realizes w' n →
      w.length = w'.length → w = w'
  | [], w', n, hn, hw, hw', hlen => by
      have hnil : w' = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen.symm)
      simp [hnil]
  | a :: w, [], n, hn, hw, hw', hlen => by
      simp at hlen
  | a :: w, b :: w', n, hn, hw, hw', hlen => by
      obtain ⟨hda, hoa, hta⟩ := (realizes_cons a w n).mp hw
      obtain ⟨hdb, hob, htb⟩ := (realizes_cons b w' n).mp hw'
      have hab : a = b := pow_div_odd_unique hda hdb hoa hob
      subst hab
      have hlen' : w.length = w'.length := by simpa using hlen
      have htail : w = w' :=
        realizes_word_unique_of_odd w w' ((3 * n + 1) / 2 ^ a) hoa hta htb hlen'
      rw [htail]

/-- 不存在统一的固定步数：若每个奇数 `n > 1` 都能在**恰好** `r` 步内下降，
取 `n = 2^{r+1} - 1`，其唯一实现的长度 `r` 词是全 1 词，而它严格上升。

`DescendsWithin r n` 要求词长恰好等于 `r`，所以本条的字面结论是
「没有统一的第 `r` 步使所有起点都低于初值」。更强的「同一起点对所有前缀都不下降」
见 `no_descending_prefix_same_witness`。 -/
theorem no_uniform_descent_bound (r : ℕ) (hr : 1 ≤ r) :
    ¬ ∀ n : ℕ, Odd n → 1 < n → DescendsWithin r n := by
  intro hall
  obtain ⟨hodd, hgt1, hreal, hasc⟩ := long_ascent_family r hr
  obtain ⟨w, hwlen, hwreal, hwdesc⟩ := hall (2 ^ (r + 1) - 1) hodd hgt1
  have hwEq : w = List.replicate r 1 := by
    apply realizes_word_unique_of_odd w (List.replicate r 1) (2 ^ (r + 1) - 1)
      hodd hwreal hreal
    rw [hwlen, List.length_replicate]
  rw [hwEq] at hwdesc
  exact absurd hwdesc (not_lt.mpr (le_of_lt hasc))

end FormalDerivativeCollatz
