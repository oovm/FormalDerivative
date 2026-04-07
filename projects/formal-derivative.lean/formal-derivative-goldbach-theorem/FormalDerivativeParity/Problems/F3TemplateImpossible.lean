import Mathlib
import FormalDerivativeParity.Problems.F3IrreducibleSupply
import FormalDerivativeParity.Problems.F3CubicCRT
import FormalDerivativeParity.Problems.MonicDegreeFintype

/-!
# 固定模板清单必被 CRT 反例击败

证明蓝图 §7.3 的方法论结论：任何在读取目标 $H$ 之前预先选定的常数规模候选清单
$P_1,\dots,P_t$（次数均为 $3h-1$），都不可能在所有 $h$ 次首一 $H$ 上成功。

本模块证明其精确有限形式：只要 $h\ge t(t+1)/2$，就存在首一 $h$ 次 $H$，使每个
$$Q_i=H^3-P_i$$
都含真因子 $L_i$（$L_i$ 为次数 $i+1$ 的首一不可约多项式），从而都可约。

构造：$L_1,\dots,L_t$ 两两互素（`exists_coprime_irreducible_family`），用
`exists_cubic_crt` 解 $H_0^3\equiv P_i\pmod{L_i}$，再把 $H_0$ 对 $M=\prod L_i$
取余并加 $M\cdot X^{h-\deg M}$ 抬成首一 $h$ 次。
-/

namespace FormalDerivativeParity

open Polynomial

set_option maxHeartbeats 2000000

/-- $\sum_{i<t}(i+1)=t(t+1)/2$。 -/
theorem sum_fin_succ_eq (t : ℕ) :
    (∑ i : Fin t, ((i : ℕ) + 1)) = t * (t + 1) / 2 := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp only [smul_eq_mul, mul_one]
  have h1 : (∑ i : Fin t, (i : ℕ)) = t * (t - 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => i)]
    exact Finset.sum_range_id t
  rw [h1]
  obtain ⟨k, hk⟩ := Nat.even_mul_pred_self t
  rw [hk]
  have ht : t * (t + 1) = 2 * (k + t) := by
    have hsplit : t * (t + 1) = t * (t - 1) + 2 * t := by
      cases t with
      | zero => simp
      | succ n =>
          simp only [Nat.add_sub_cancel]
          ring
    rw [hsplit, hk]
    ring
  rw [ht, show k + k = k * 2 from by ring, show 2 * (k + t) = (k + t) * 2 from by ring,
    Nat.mul_div_left _ (by norm_num : 0 < 2),
    Nat.mul_div_left _ (by norm_num : 0 < 2)]

/-- **固定模板清单必被击败**：对任意 $t$ 个次数 $3h-1$ 的候选 $P_i$，当
$t(t+1)/2\le h$ 时存在首一 $h$ 次 $H$，使所有 $H^3-P_i$ 可约。 -/
theorem template_defeated (t h : ℕ) (P : Fin t → (ZMod 3)[X])
    (hh : 0 < h) (hD : t * (t + 1) / 2 ≤ h)
    (hdegP : ∀ i, (P i).natDegree = 3 * h - 1) :
    ∃ H : (ZMod 3)[X], H.Monic ∧ H.natDegree = h ∧
      ∀ i, ¬ Irreducible (H ^ 3 - P i) := by
  classical
  -- 互素不可约模数族
  obtain ⟨L, hLmi, hLdeg, hLcop⟩ := exists_coprime_irreducible_family t
  -- CRT 解
  obtain ⟨H₀, hH₀⟩ := exists_cubic_crt t L P (fun i => (hLmi i).1)
    (fun i => (hLmi i).2) hLcop
  -- 乘积模数
  set M : (ZMod 3)[X] := ∏ i : Fin t, L i with hM
  have hMmon : M.Monic := by
    rw [hM]
    exact monic_prod_of_monic _ _ fun i _ => (hLmi i).1
  have hMdeg : M.natDegree = t * (t + 1) / 2 := by
    rw [hM, natDegree_prod (s := Finset.univ) (f := L)
      (fun i _ => (hLmi i).1.ne_zero)]
    rw [Finset.sum_congr rfl (fun i _ => hLdeg i)]
    exact sum_fin_succ_eq t
  have hMle : M.natDegree ≤ h := by
    rw [hMdeg]
    exact hD
  -- 抬升为首一 h 次
  set S : (ZMod 3)[X] := X ^ (h - M.natDegree) with hS
  set H : (ZMod 3)[X] := M * S + H₀ %ₘ M with hH
  have hSmon : S.Monic := by
    rw [hS]
    exact monic_X_pow _
  have hMSmon : (M * S).Monic := hMmon.mul hSmon
  have hMSdeg : (M * S).natDegree = h := by
    rw [hS, natDegree_mul hMmon.ne_zero hSmon.ne_zero, natDegree_X_pow, hMdeg]
    omega
  have hmodlt : (H₀ %ₘ M).natDegree < (M * S).natDegree := by
    rw [hMSdeg]
    rcases eq_or_ne (H₀ %ₘ M) 0 with h0 | h0
    · rw [h0, natDegree_zero]
      omega
    · have hlt : (H₀ %ₘ M).degree < M.degree := degree_modByMonic_lt H₀ hMmon
      rw [degree_eq_natDegree h0, degree_eq_natDegree hMmon.ne_zero] at hlt
      have hle : (H₀ %ₘ M).natDegree < M.natDegree := by exact_mod_cast hlt
      omega
  have hHmon : H.Monic ∧ H.natDegree = h := by
    have := monic_add_of_natDegree_lt hMSmon hmodlt
    rw [hH]
    simpa [hMSdeg] using this
  refine ⟨H, hHmon.1, hHmon.2, ?_⟩
  -- 每个候选端都可约
  intro i
  have hLiM : L i ∣ M := by
    rw [hM]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hMdiff : M ∣ H - H₀ := by
    have hdiv := modByMonic_add_div H₀ M
    refine ⟨S - H₀ /ₘ M, ?_⟩
    rw [hH]
    linear_combination hdiv
  have hLiDiff : L i ∣ H - H₀ := hLiM.trans hMdiff
  have hLiCube : L i ∣ H ^ 3 - H₀ ^ 3 := by
    have hfac : H ^ 3 - H₀ ^ 3 = (H - H₀) * (H ^ 2 + H * H₀ + H₀ ^ 2) := by ring
    rw [hfac]
    exact dvd_mul_of_dvd_left hLiDiff _
  have hLiQ : L i ∣ H ^ 3 - P i := by
    have hsplit : H ^ 3 - P i = (H ^ 3 - H₀ ^ 3) + (H₀ ^ 3 - P i) := by ring
    rw [hsplit]
    exact dvd_add hLiCube (hH₀ i)
  -- 真因子 ⇒ 可约
  intro hirr
  obtain ⟨R, hR⟩ := hLiQ
  have hQdeg : (H ^ 3 - P i).natDegree = 3 * h := by
    have hH3deg : (H ^ 3).natDegree = 3 * h := by
      rw [natDegree_pow, hHmon.2, mul_comm]
    have hPdeg : (P i).natDegree < (H ^ 3).natDegree := by
      rw [hH3deg, hdegP i]
      omega
    rw [natDegree_sub_eq_left_of_natDegree_lt hPdeg, hH3deg]
  have hLind : ¬ IsUnit (L i) := by
    intro hu
    have hd := (isUnit_iff_degree_eq_zero (R := ZMod 3)).mp hu
    rw [degree_eq_natDegree (hLmi i).1.ne_zero, hLdeg i] at hd
    have : ((i : ℕ) + 1) = 0 := by exact_mod_cast hd
    omega
  have hRne : R ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hR
    have : (H ^ 3 - P i).natDegree = 0 := by rw [hR]; simp
    rw [hQdeg] at this
    omega
  have hRdeg : R.natDegree = 3 * h - ((i : ℕ) + 1) := by
    have hmul := natDegree_mul (hLmi i).1.ne_zero hRne
    rw [← hR] at hmul
    rw [hQdeg, hLdeg i] at hmul
    omega
  have hi3 : (i : ℕ) + 1 < 3 * h := by
    have hi : (i : ℕ) + 1 ≤ t := by
      have := i.isLt
      omega
    have htle : t ≤ t * (t + 1) / 2 := by
      rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
      exact Nat.mul_le_mul_left t (by omega)
    have : (i : ℕ) + 1 ≤ h := le_trans hi (le_trans htle hD)
    omega
  have hRind : ¬ IsUnit R := by
    intro hu
    have hd := (isUnit_iff_degree_eq_zero (R := ZMod 3)).mp hu
    rw [degree_eq_natDegree hRne, hRdeg] at hd
    have : 3 * h - ((i : ℕ) + 1) = 0 := by exact_mod_cast hd
    omega
  rcases hirr.isUnit_or_isUnit hR with hu | hu
  · exact hLind hu
  · exact hRind hu

end FormalDerivativeParity
