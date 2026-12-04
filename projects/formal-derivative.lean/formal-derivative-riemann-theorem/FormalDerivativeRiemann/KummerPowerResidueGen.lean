import FormalDerivativeRiemann.KummerCubicBombieriBaseGen

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 任意 `m` 的 Kummer 参数空间维数：剩余类置换（逻辑块 S41）

对 `y^m = D(x)`（`deg D = d`、`gcd(m,d)=1`），第 `j` 个分量的极点阶形如
`j·d + m·i`。参数空间 `ParamM` 的分量次数预算是 `(t − j·d)/m + 1`
（`j = 0, …, m−1`），其维数之和应为 `t − g + 1`（`g = (m−1)(d−1)/2`）。

本块给出核心组合事实：

* `residue_inj`：`gcd(m,d)=1` 时 `j ↦ (t − j·d) % m` 在 `{0,…,m−1}` 上单射；
* `sum_residues`：这些余数是 `{0,…,m−1}` 的一个排列，故
  `Σ_{j<m} (t − j·d) % m = m(m−1)/2 =: A`（以 `2A = m(m−1)` 表述，避免除法）。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

/-- **互素剩余类单射（`j ≤ i` 情形）**。 -/
theorem residue_inj_of_le {m d t : ℕ} (hm : 0 < m) (hco : Nat.Coprime m d)
    (ht : (m - 1) * d ≤ t) {i j : ℕ} (hi : i < m) (hj : j < m)
    (hji : j ≤ i) (h : (t - i * d) % m = (t - j * d) % m) : i = j := by
  have hdi : i * d ≤ t := le_trans (Nat.mul_le_mul_right d (by omega)) ht
  have hdj : j * d ≤ t := le_trans (Nat.mul_le_mul_right d (by omega)) ht
  -- 余数相同 ⇒ `m` 整除两数之差
  have hcong : (t - j * d) % m = (t - i * d) % m := h.symm
  have hdiv1 : m ∣ (t - j * d) - (t - j * d) % m := Nat.dvd_sub_mod (n := m) (t - j * d)
  have hdiv2 : m ∣ (t - i * d) - (t - i * d) % m := Nat.dvd_sub_mod (n := m) (t - i * d)
  have hdvd : m ∣ (t - j * d) - (t - i * d) := by
    have h1 : (t - j * d) % m ≤ t - j * d := Nat.mod_le _ _
    have h2 : (t - i * d) % m ≤ t - i * d := Nat.mod_le _ _
    have hsub : (t - j * d) - (t - j * d) % m - ((t - i * d) - (t - i * d) % m)
        = (t - j * d) - (t - i * d) := by
      rw [hcong]
      omega
    rw [← hsub]
    exact Nat.dvd_sub hdiv1 hdiv2
  have hdvd' : m ∣ (i - j) * d := by
    have h1 : (i - j) * d = i * d - j * d := Nat.sub_mul i j d
    have h2 : (t - j * d) - (t - i * d) = i * d - j * d := by omega
    rw [h1, ← h2]
    exact hdvd
  have hmd : m ∣ i - j := hco.dvd_of_dvd_mul_right hdvd'
  have hlt : i - j < m := lt_of_le_of_lt (Nat.sub_le _ _) hi
  have h0 : i - j = 0 := Nat.eq_zero_of_dvd_of_lt hmd hlt
  omega

/-- **互素剩余类单射**：`gcd(m,d)=1`、`(m−1)d ≤ t` 时，
`j ↦ (t − j·d) % m` 在 `{0,…,m−1}` 上单射。 -/
theorem residue_inj {m d t : ℕ} (hm : 0 < m) (hco : Nat.Coprime m d)
    (ht : (m - 1) * d ≤ t) {i j : ℕ} (hi : i < m) (hj : j < m)
    (h : (t - i * d) % m = (t - j * d) % m) : i = j := by
  rcases le_total j i with hji | hij
  · exact residue_inj_of_le hm hco ht hi hj hji h
  · exact (residue_inj_of_le hm hco ht hj hi hij h.symm).symm

/-- **余数之和**：`gcd(m,d)=1`、`(m−1)d ≤ t` 时
`Σ_{j<m} (t − j·d) % m = A`（`2A = m(m−1)`）。 -/
theorem sum_residues {m d t A : ℕ} (hm : 0 < m) (hco : Nat.Coprime m d)
    (ht : (m - 1) * d ≤ t) (hA : 2 * A = m * (m - 1)) :
    ∑ j ∈ Finset.range m, (t - j * d) % m = A := by
  have hinj : Set.InjOn (fun j => (t - j * d) % m) (Finset.range m) := by
    intro i hi j hj h
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    exact residue_inj hm hco ht hi hj h
  have hcard : (Finset.image (fun j => (t - j * d) % m) (Finset.range m)).card = m := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hsub : Finset.image (fun j => (t - j * d) % m) (Finset.range m) ⊆ Finset.range m := by
    intro r hr
    rw [Finset.mem_image] at hr
    obtain ⟨j, -, rfl⟩ := hr
    exact Finset.mem_range.mpr (Nat.mod_lt _ hm)
  have himg : Finset.image (fun j => (t - j * d) % m) (Finset.range m) = Finset.range m :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_range])
  have hsum := Finset.sum_image (s := Finset.range m)
    (g := fun j => (t - j * d) % m) (f := fun r => r) hinj
  rw [himg, Finset.sum_range_id] at hsum
  have hhalf : m * (m - 1) / 2 = A := by
    rw [← hA, Nat.mul_comm 2 A, Nat.mul_div_cancel A (by norm_num : 0 < 2)]
  rw [hhalf] at hsum
  exact hsum.symm

end FormalDerivativeRiemann
