import FormalDerivativeParity.Estimates.BalancedSemiprime
import FormalDerivativeParity.Estimates.PrimeIntervalGrading
import Mathlib.Tactic

/-!
# 固定和的分组恒等式：半素数余项按较小素因子无重复拆分

固定偶数 `N`，考察 `N = p + m`，其中 `p` 取素数窗口中的素数，`m ≥ 2`
是半素数余项。用 `E_r[m] = v_r(m)[m]` 的读数把 `m` 写成 `m = r * q`
（`r` 为最小素因子，`r ≤ q`）；平衡区间只取 `r < q`，平方 `r = q` 单列。

本模块证明一条**有限的、无遗漏无重复**的分组恒等式：

    Σ_{p ∈ 窗口, N-p 是平衡半素数} w(p)
      = Σ_{r ∈ I} Σ_{q ∈ 窗口, q 素, r < q, N-rq 素} w(N - r q).

两端使用同一窗口、同一权重 `w`。左端按 `p` 计数，右端按最小素因子 `r`
分组；`Finset.sum_bij` 的双射是

    p ↦ (Nat.minFac (N - p), (N - p) / Nat.minFac (N - p)),

其逆为 `(r, q) ↦ N - r * q`。唯一性来自
`semiprime_small_factor_unique`：半素数 `r q`（`r < q`）的最小素因子唯一等于 `r`。

**范围说明**

* 恒等式对任意 `N` 成立；哥德巴赫应用取偶数 `N`，但重新分组本身不需要偶性。
* `I` 可以是任意有限集；若 `I` 取素数区间，右端只保留 `r ∈ I` 的项。
* `Ω m = 2` 排除单位余项 `m = 1`；`r < q` 排除平方余项 `r = q`。
  这两类贡献不在本恒等式内，需另行记账。
* 这是有限计数恒等式，不含任何解析估计；`B_I` 的上界仍待独立证明。
-/

namespace FormalDerivativeParity

open scoped BigOperators

/-- 对相异素数 `r < q`，`r * q` 的最小素因子是 `r`。 -/
theorem minFac_mul_eq_left {r q : ℕ} (hr : r.Prime) (hq : q.Prime) (hrq : r < q) :
    Nat.minFac (r * q) = r := by
  have hm1 : r * q ≠ 1 := by nlinarith [hr.two_le, hq.two_le]
  have hmin_prime : (Nat.minFac (r * q)).Prime := Nat.minFac_prime hm1
  have hmin_dvd : Nat.minFac (r * q) ∣ r * q := Nat.minFac_dvd _
  have hmin_le : Nat.minFac (r * q) ≤ r :=
    Nat.minFac_le_of_dvd hr.two_le ⟨q, rfl⟩
  have hsq : Nat.minFac (r * q) * Nat.minFac (r * q) ≤ r * q := by
    have h1 : Nat.minFac (r * q) * Nat.minFac (r * q) ≤ r * r :=
      Nat.mul_le_mul hmin_le hmin_le
    have h2 : r * r ≤ r * q := Nat.mul_le_mul_left r hrq.le
    omega
  exact semiprime_small_factor_unique hr hq hrq.le hmin_prime hmin_dvd hsq

/-- `Ω m = 2` 时，`m` 的最小素因子 `r` 与余因子 `q` 都是素数，`m = r q`，`r ≤ q`。 -/
theorem semiprime_minFac_structure {m : ℕ} (hm : 0 < m) (h : omega m = 2) :
    (Nat.minFac m).Prime ∧ (m / Nat.minFac m).Prime ∧
      m = Nat.minFac m * (m / Nat.minFac m) ∧
      Nat.minFac m ≤ m / Nat.minFac m := by
  obtain ⟨r0, q0, hr0, hq0, hm_eq, hr0q0⟩ := semiprime_of_omega_eq_two h
  have hmin_dvd : Nat.minFac m ∣ m := Nat.minFac_dvd _
  have hm1 : m ≠ 1 := by
    rintro rfl
    simp at h
  have hmin_prime : (Nat.minFac m).Prime := Nat.minFac_prime hm1
  have hmin_le : Nat.minFac m ≤ r0 :=
    Nat.minFac_le_of_dvd hr0.two_le ⟨q0, hm_eq⟩
  have hsq : Nat.minFac m * Nat.minFac m ≤ r0 * q0 := by
    have h1 : Nat.minFac m * Nat.minFac m ≤ r0 * r0 :=
      Nat.mul_le_mul hmin_le hmin_le
    have h2 : r0 * r0 ≤ r0 * q0 := Nat.mul_le_mul_left r0 hr0q0
    omega
  have hmin_dvd' : Nat.minFac m ∣ r0 * q0 := by
    rw [← hm_eq]
    exact hmin_dvd
  have hmin_eq : Nat.minFac m = r0 :=
    semiprime_small_factor_unique hr0 hq0 hr0q0 hmin_prime hmin_dvd' hsq
  have hdiv : m / Nat.minFac m = q0 := by
    rw [hmin_eq, hm_eq, Nat.mul_div_right q0 hr0.pos]
  exact ⟨hmin_prime, by rw [hdiv]; exact hq0, by rw [hdiv, hmin_eq, hm_eq],
    by rw [hdiv, hmin_eq]; exact hr0q0⟩

/-- 固定和的素数窗口：`p ≤ N` 的素数。 -/
def primeWindow (N : ℕ) : Finset ℕ :=
  (Finset.range (N + 1)).filter Nat.Prime

/-- 余项 `N - p` 是半素数，最小素因子在 `I` 中且严格小于余因子（平方单列）。 -/
def BalancedSemiprimeIn (N : ℕ) (I : Finset ℕ) (p : ℕ) : Prop :=
  0 < N - p ∧ omega (N - p) = 2 ∧ Nat.minFac (N - p) ∈ I ∧
    Nat.minFac (N - p) < (N - p) / Nat.minFac (N - p)

/-- 平衡半素数余项不是单位余项 `m = 1`。 -/
theorem balanced_remainder_ne_one {N : ℕ} {I : Finset ℕ} {p : ℕ}
    (h : BalancedSemiprimeIn N I p) : N - p ≠ 1 := by
  obtain ⟨-, homega, -⟩ := h
  intro h1
  rw [h1] at homega
  simp at homega

/-- 左端：按 `p` 计权的平衡半素数余项总权重。 -/
noncomputable def balancedWeight (N : ℕ) (I : Finset ℕ) (w : ℕ → ℝ) : ℝ := by
  classical
  exact ∑ p ∈ (primeWindow N).filter (fun p => BalancedSemiprimeIn N I p), w p

/-- 右端：按最小素因子 `r` 分组，对满足 `r < q`、`q` 与 `N - r q` 都为素数的项求和。 -/
noncomputable def groupedWeight (N : ℕ) (I : Finset ℕ) (w : ℕ → ℝ) : ℝ := by
  classical
  exact ∑ t ∈ (I.product (primeWindow N)).filter (fun t =>
      t.1.Prime ∧ t.1 < t.2 ∧ Nat.Prime (N - t.1 * t.2)), w (N - t.1 * t.2)

/-- **固定和分组恒等式**：无遗漏、无重复。
同一窗口、同一权重；`r < q` 排除平方，`Ω m = 2` 排除单位余项。 -/
theorem balancedWeight_eq_groupedWeight (N : ℕ) (I : Finset ℕ) (w : ℕ → ℝ) :
    balancedWeight N I w = groupedWeight N I w := by
  classical
  unfold balancedWeight groupedWeight
  refine Finset.sum_bij
    (fun p _ => (Nat.minFac (N - p), (N - p) / Nat.minFac (N - p)))
    ?hmem ?hinj ?hsurj ?heq
  · intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨hpwin, hpbal⟩ := hp
    rw [primeWindow, Finset.mem_filter] at hpwin
    obtain ⟨hpN, hpprime⟩ := hpwin
    rw [BalancedSemiprimeIn] at hpbal
    obtain ⟨hm0, homega, hminI, hminlt⟩ := hpbal
    set m := N - p with hm
    obtain ⟨hminprime, hqprime, hmfac, hminle⟩ :=
      semiprime_minFac_structure hm0 homega
    have hqwin : m / Nat.minFac m ∈ primeWindow N := by
      rw [primeWindow, Finset.mem_filter]
      refine ⟨?_, hqprime⟩
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (by
        have hqle_m : m / Nat.minFac m ≤ m := Nat.div_le_self _ _
        exact le_trans hqle_m (by omega)))
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hminI, hqwin⟩, ?_⟩
    have hp_eq : N - Nat.minFac m * (m / Nat.minFac m) = p := by
      rw [← hmfac]
      omega
    exact ⟨hminprime, hminlt, by rw [hp_eq]; exact hpprime⟩
  · intro p1 hp1 p2 hp2 heq
    rw [Finset.mem_filter] at hp1 hp2
    obtain ⟨hp1win, hp1bal⟩ := hp1
    obtain ⟨hp2win, hp2bal⟩ := hp2
    rw [primeWindow, Finset.mem_filter] at hp1win hp2win
    obtain ⟨hp1N, -⟩ := hp1win
    obtain ⟨hp2N, -⟩ := hp2win
    rw [BalancedSemiprimeIn] at hp1bal hp2bal
    obtain ⟨hm01, homega1, -⟩ := hp1bal
    obtain ⟨hm02, homega2, -⟩ := hp2bal
    set m1 := N - p1 with hm1
    set m2 := N - p2 with hm2
    obtain ⟨-, -, hmfac1, -⟩ := semiprime_minFac_structure hm01 homega1
    obtain ⟨-, -, hmfac2, -⟩ := semiprime_minFac_structure hm02 homega2
    have hfst : m1.minFac = m2.minFac := by simpa using congrArg Prod.fst heq
    have hsnd : m1 / m1.minFac = m2 / m2.minFac := by simpa using congrArg Prod.snd heq
    have hm_eq : m1 = m2 := by
      calc m1 = Nat.minFac m1 * (m1 / Nat.minFac m1) := hmfac1
        _ = Nat.minFac m2 * (m2 / Nat.minFac m2) := by rw [hsnd, hfst]
        _ = m2 := hmfac2.symm
    omega
  · intro t ht
    rw [Finset.mem_filter] at ht
    obtain ⟨htprod, htcond⟩ := ht
    obtain ⟨hrI, hqwin⟩ := Finset.mem_product.mp htprod
    rw [primeWindow, Finset.mem_filter] at hqwin
    obtain ⟨hqN, hqprime⟩ := hqwin
    obtain ⟨hrprime, hrlt, hpNprime⟩ := htcond
    have hpos : 0 < N - t.1 * t.2 := hpNprime.pos
    have hrq_pos : 0 < t.1 * t.2 := mul_pos hrprime.pos hqprime.pos
    have hrq_le : t.1 * t.2 ≤ N := by omega
    refine ⟨N - t.1 * t.2, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [primeWindow, Finset.mem_filter]
        exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le _ _)), hpNprime⟩
      · rw [BalancedSemiprimeIn]
        have hm_eq : N - (N - t.1 * t.2) = t.1 * t.2 := by omega
        have homega : omega (N - (N - t.1 * t.2)) = 2 := by
          rw [hm_eq, omega_mul hrprime.ne_zero hqprime.ne_zero, omega_prime hrprime,
            omega_prime hqprime]
        refine ⟨by omega, homega, ?_, ?_⟩
        · rw [hm_eq, minFac_mul_eq_left hrprime hqprime hrlt]
          exact hrI
        · rw [hm_eq, minFac_mul_eq_left hrprime hqprime hrlt,
            Nat.mul_div_right t.2 hrprime.pos]
          exact hrlt
    · apply Prod.ext
      · have hm_eq : N - (N - t.1 * t.2) = t.1 * t.2 := by omega
        rw [hm_eq, minFac_mul_eq_left hrprime hqprime hrlt]
      · have hm_eq : N - (N - t.1 * t.2) = t.1 * t.2 := by omega
        rw [hm_eq, minFac_mul_eq_left hrprime hqprime hrlt, Nat.mul_div_right t.2 hrprime.pos]
  · intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨-, hpbal⟩ := hp
    rw [BalancedSemiprimeIn] at hpbal
    obtain ⟨hm0, homega, -⟩ := hpbal
    set m := N - p with hm
    obtain ⟨-, -, hmfac, -⟩ := semiprime_minFac_structure hm0 homega
    have hp_eq : N - Nat.minFac m * (m / Nat.minFac m) = p := by
      rw [← hmfac]
      omega
    rw [hp_eq]

end FormalDerivativeParity
