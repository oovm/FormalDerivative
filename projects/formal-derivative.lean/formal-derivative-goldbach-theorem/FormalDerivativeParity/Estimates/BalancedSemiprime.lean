import Mathlib.Tactic
import Mathlib.Data.Nat.Prime.Basic

import FormalDerivativeParity.Grading.Omega

/-!
# 平衡半素数表示：形式导数辨认与范围记账

固定偶数 `N`，考察 `N = p + m`，其中 `p` 为素数、`m` 按重数恰有两个素因子。
用 `E_r[m] = v_r(m)[m]`，`m = r * q` 且 `r ≤ q` 由最小素因子唯一确定；
这就是平衡区间 `√N/2 ≤ r ≤ q` 的样本。

本模块只形式化**有限对象与组合记账**：

* `semiprime_of_omega_eq_two`：`Ω m = 2` 等价于 `m = r * q`（`r, q` 素，`r ≤ q`）；
* `BalancedTriple` 与 `balancedCount`：平衡表示的有限计数对象；
* `balanced_q_sq_le`：平衡区间下 `q ^ 2 ≤ 4 N`，即 `q < 2 √N`；
* `balanced_r_dvd_imp_eq`：`r ∣ N` 的例外情形必为 `p = r`。

**未证目标**（解析上界，本包不宣称）：对每个充分大的偶数一致地

    B_bal(N) ≪ 𝔖(N) * N / (log N) ^ 3 。

这条界若成立，可从一素加至多两素因子的总量中扣掉整个平衡区间；它仍不推出素数余项为正。
-/

namespace FormalDerivativeParity

/-- 平衡半素数表示 `N = p + r * q` 的全部条件，用 `N ≤ 4 r ^ 2` 表示 `√N / 2 ≤ r`。 -/
def BalancedTriple (N p r q : ℕ) : Prop :=
  p.Prime ∧ r.Prime ∧ q.Prime ∧ N = p + r * q ∧ N ≤ 4 * r * r ∧ r ≤ q

/-- 平衡表示的有限计数：在 `[0, N]` 的三元箱中筛选 `BalancedTriple`。 -/
noncomputable def balancedCount (N : ℕ) : ℕ := by
  classical
  exact ((((Finset.range (N + 1)).product (Finset.range (N + 1))).product
    (Finset.range (N + 1))).filter
      (fun t => BalancedTriple N t.1.1 t.1.2 t.2)).card

/-- `Ω m = 2` 的余项恰是 `m = r * q`（`r, q` 素），并按大小取 `r ≤ q`。
这是把 `E_r` 读数与半素数分组对齐的形式导数一步。 -/
theorem semiprime_of_omega_eq_two {m : ℕ} (h : omega m = 2) :
    ∃ r q, r.Prime ∧ q.Prime ∧ m = r * q ∧ r ≤ q := by
  have hm0 : m ≠ 0 := by rintro rfl; simp at h
  have hm1 : m ≠ 1 := by rintro rfl; simp at h
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hm1
  set s := m / p with hs
  have hs0 : s ≠ 0 := by
    intro hs0
    have hsp : m / p = 0 := by rw [← hs]; exact hs0
    exact hm0 (by rw [show m = p * (m / p) from (Nat.mul_div_cancel' hpdvd).symm, hsp,
      mul_zero])
  have hm_eq : m = p * s := by
    rw [hs]
    exact (Nat.mul_div_cancel' hpdvd).symm
  have homega : omega m = 1 + omega s := by
    rw [hm_eq, omega_mul hp.ne_zero hs0, omega_prime hp]
  have hs1 : omega s = 1 := by omega
  have hsprime : s.Prime := omega_eq_one_iff.mp hs1
  rcases le_total p s with hps | hsp
  · exact ⟨p, s, hp, hsprime, hm_eq, hps⟩
  · exact ⟨s, p, hsprime, hp, by rw [hm_eq, mul_comm], hsp⟩

/-- 平衡区间把第二个因子压到 `q ^ 2 ≤ 4 N`，即 `q < 2 √N`。 -/
theorem balanced_q_sq_le {N p r q : ℕ} (ht : BalancedTriple N p r q) :
    q * q ≤ 4 * N := by
  obtain ⟨hp, hr, hq, hN, hbal, hrq⟩ := ht
  have hrpos : 0 < r := hr.pos
  have hNpos : 0 < N := by
    have : 2 ≤ p := hp.two_le
    omega
  -- r * q ≤ N
  have hrqN : r * q ≤ N := by omega
  -- 4 * r ^ 2 ≥ N
  have hbal' : N ≤ 4 * (r * r) := by nlinarith
  nlinarith [hrqN, hbal', hrpos, hNpos, Nat.mul_le_mul hrqN hrqN]

/-- `r ∣ N` 的例外情形：此时素数 `p = N - r * q` 必等于 `r`。 -/
theorem balanced_r_dvd_imp_eq {N p r q : ℕ} (ht : BalancedTriple N p r q)
    (hdvd : r ∣ N) : p = r := by
  obtain ⟨hp, hr, -, hN, -, -⟩ := ht
  have hrqN : r * q ≤ N := by omega
  have hdvd_prod : r ∣ r * q := Dvd.intro q rfl
  have hdvd_p : r ∣ p := by
    have hsub : r ∣ N - r * q := Nat.dvd_sub hdvd hdvd_prod
    have heq : N - r * q = p := by rw [hN, Nat.add_sub_cancel]
    rwa [heq] at hsub
  exact (Nat.prime_dvd_prime_iff_eq hr hp).mp hdvd_p ▸ rfl

end FormalDerivativeParity
