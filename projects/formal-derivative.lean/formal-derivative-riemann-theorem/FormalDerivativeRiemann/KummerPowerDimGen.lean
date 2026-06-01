import FormalDerivativeRiemann.KummerPowerResidueGen

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 任意 `m` 的 Kummer 参数空间维数（逻辑块 S42）

在 S41（互素剩余类置换）的基础上，把参数空间
`ParamM` 的分量预算 `(t − j·d)/m + 1`（`j = 0, …, m−1`）求和：

* `sum_divs`：`Σ_{j<m} (t − j·d)/m = t − g − (m−1)`；
* **`dims_sum_M`**：`Σ_{j<m} ((t − j·d)/m + 1) = t − g + 1`
  （`g = (m−1)(d−1)/2`，以 `2g = (m−1)(d−1)` 表述）。

这正是 `dim L(t·∞) = t − g + 1` 的 Riemann–Roch 维数公式在
Kummer 覆盖 `y^m = D(x)` 上的参数侧版本。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

/-- `2g = (m−1)(d−1)`、`(m−1)d ≤ t`、`1 ≤ d` ⇒ `g + (m−1) ≤ t`。 -/
theorem g_add_le_of {m d t g : ℕ} (hd1 : 1 ≤ d) (hg : 2 * g = (m - 1) * (d - 1))
    (ht : (m - 1) * d ≤ t) : g + (m - 1) ≤ t := by
  have hgle : g ≤ (m - 1) * (d - 1) := by omega
  have hdg : (m - 1) * (d - 1) + (m - 1) = (m - 1) * d := by
    rw [← Nat.mul_succ]
    congr 1
    omega
  omega

/-- **商之和**：`Σ_{j<m} (t − j·d)/m = t − g − (m−1)`。 -/
theorem sum_divs {m d t g A : ℕ} (hm : 0 < m) (hd1 : 1 ≤ d) (hco : Nat.Coprime m d)
    (ht : (m - 1) * d ≤ t) (hg : 2 * g = (m - 1) * (d - 1))
    (hA : 2 * A = m * (m - 1)) :
    ∑ j ∈ Finset.range m, (t - j * d) / m = t - g - (m - 1) := by
  -- 逐项：`(t−jd) − (t−jd)%m = m·((t−jd)/m)`
  have hterm : ∀ j, (t - j * d) - (t - j * d) % m = m * ((t - j * d) / m) := by
    intro j
    exact Nat.sub_eq_of_eq_add (Nat.div_add_mod (t - j * d) m).symm
  have h1 : ∑ j ∈ Finset.range m, ((t - j * d) - (t - j * d) % m)
      = m * ∑ j ∈ Finset.range m, (t - j * d) / m := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => hterm j)
  have hsplit : ∑ j ∈ Finset.range m, ((t - j * d) - (t - j * d) % m)
      = (∑ j ∈ Finset.range m, (t - j * d)) - (∑ j ∈ Finset.range m, (t - j * d) % m) := by
    have hadd : (∑ j ∈ Finset.range m, ((t - j * d) - (t - j * d) % m))
        + (∑ j ∈ Finset.range m, (t - j * d) % m)
        = ∑ j ∈ Finset.range m, (t - j * d) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _ => Nat.sub_add_cancel (Nat.mod_le _ _))
    exact (Nat.sub_eq_of_eq_add hadd.symm).symm
  have hjdle : ∀ j ∈ Finset.range m, j * d ≤ t := by
    intro j hj
    rw [Finset.mem_range] at hj
    exact le_trans (Nat.mul_le_mul_right d (by omega)) ht
  have hsumt : ∑ j ∈ Finset.range m, (t - j * d) = m * t - d * A := by
    have hadd : (∑ j ∈ Finset.range m, (t - j * d)) + (∑ j ∈ Finset.range m, j * d)
        = m * t := by
      rw [← Finset.sum_add_distrib]
      trans ∑ j ∈ Finset.range m, t
      · exact Finset.sum_congr rfl (fun j hj => Nat.sub_add_cancel (hjdle j hj))
      · rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
    have hjd : ∑ j ∈ Finset.range m, j * d = d * A := by
      rw [← Finset.sum_mul, Finset.sum_range_id]
      have hhalf : m * (m - 1) / 2 = A := by
        rw [← hA, Nat.mul_comm 2 A, Nat.mul_div_cancel A (by norm_num : 0 < 2)]
      rw [hhalf]
      ring
    rw [hjd] at hadd
    exact (Nat.sub_eq_of_eq_add hadd.symm).symm
  have hsumr : ∑ j ∈ Finset.range m, (t - j * d) % m = A :=
    sum_residues hm hco ht hA
  have hmQ : m * ∑ j ∈ Finset.range m, (t - j * d) / m = (m * t - d * A) - A := by
    rw [← h1, hsplit, hsumt, hsumr]
  -- `A(d+1) = m(g + (m−1))`
  have hAd : A * (d + 1) = m * (g + (m - 1)) := by
    have hd1' : d = (d - 1) + 1 := by omega
    have h2 : 2 * (A * (d + 1)) = 2 * (m * (g + (m - 1))) := by
      have hA' : 2 * A = m * (m - 1) := hA
      have hg' : 2 * g = (m - 1) * (d - 1) := hg
      nlinarith [hd1', hA', hg']
    exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) h2
  have hQ : ∑ j ∈ Finset.range m, (t - j * d) / m = t - (g + (m - 1)) := by
    apply Nat.eq_of_mul_eq_mul_left hm
    calc m * (∑ j ∈ Finset.range m, (t - j * d) / m)
        = (m * t - d * A) - A := hmQ
      _ = m * t - (d * A + A) := by rw [Nat.sub_sub]
      _ = m * t - A * (d + 1) := by
          congr 1
          ring
      _ = m * t - m * (g + (m - 1)) := by rw [hAd]
      _ = m * (t - (g + (m - 1))) := (Nat.mul_sub m t (g + (m - 1))).symm
  rw [hQ, Nat.sub_sub]

/-- **维数求和**：`Σ_{j<m} ((t − j·d)/m + 1) = t − g + 1`。 -/
theorem dims_sum_M {m d t g A : ℕ} (hm : 0 < m) (hd1 : 1 ≤ d) (hco : Nat.Coprime m d)
    (ht : (m - 1) * d ≤ t) (hg : 2 * g = (m - 1) * (d - 1))
    (hA : 2 * A = m * (m - 1)) :
    ∑ j ∈ Finset.range m, ((t - j * d) / m + 1) = t - g + 1 := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
    sum_divs hm hd1 hco ht hg hA]
  have hgm : g + (m - 1) ≤ t := g_add_le_of hd1 hg ht
  omega

end FormalDerivativeRiemann
