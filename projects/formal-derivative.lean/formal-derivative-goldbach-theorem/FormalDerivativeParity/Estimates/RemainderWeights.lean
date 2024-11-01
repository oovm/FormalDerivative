import FormalDerivativeParity.Estimates.FixedSieveBound
import Mathlib.Tactic

/-!
# 素数余项与半素数余项的权重记账

固定偶数 `N`，只看 `p ≤ N - 2` 的素数窗口，余项 `m = N - p ≥ 2`。
本模块把“素数与半素数的总权重”拆成两项，并给出一条可判定的下界：

    primeWeight ≥ L_N - (balancedWeight + outsideWeight).

其中 `L_N` 是同一窗口、同一非负权重下素数加半素数总权重的下界，
`balancedWeight` 是按较小素因子 `r ∈ I`、`r < q` 分出的平衡组，
`outsideWeight` 是其余半素数（`r ∉ I`、`r = q` 等）。

固定的 `3·5·7` 筛界只控制 `balancedWeight`（单位权）。本模块把它代入右端，
并在明确的一族 `N`（`N ≥ 4R² + 210R + 2`）上证明该筛界比“逐 `r` 的候选数
`X_r`”至少小 `6`，从而把“区间估计实际进入右端”写成可核对的 Lean 不等式。

**范围说明**：本模块不证明 `L_N` 本身，也不证明正性。若 `L_N` 不够大，
挡住正性的项在公式中明确可见（通常是 `outsideWeight` 的平凡界）。
形式减法不构成新估计；新内容是把分解、区间界与节省量都写成定理。
-/

namespace FormalDerivativeParity

open scoped BigOperators

/-- `BalancedSemiprimeIn` 的经典可判定性，便于在 `if` 中使用。 -/
noncomputable instance balancedSemiprimeInDecidable (N : ℕ) (I : Finset ℕ) (p : ℕ) :
    Decidable (BalancedSemiprimeIn N I p) :=
  Classical.dec _

/-- `p ≤ N - 2` 的素数窗口，保证余项 `N - p ≥ 2`。 -/
def goldbachWindow (N : ℕ) : Finset ℕ :=
  (Finset.range (N - 1)).filter Nat.Prime

/-- 素数与半素数余项的总权重（`Ω(N-p) ≤ 2`）。 -/
noncomputable def oneTwoWeight (N : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ p ∈ goldbachWindow N, if omega (N - p) ≤ 2 then w p else 0

/-- 素数余项权重（`Ω(N-p) = 1`）。 -/
noncomputable def primeRemainderWeight (N : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ p ∈ goldbachWindow N, if (N - p).Prime then w p else 0

/-- 半素数余项权重（`Ω(N-p) = 2`）。 -/
noncomputable def semiprimeRemainderWeight (N : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ p ∈ goldbachWindow N, if omega (N - p) = 2 then w p else 0

/-- 平衡组之外的半素数权重：`r ∉ I` 或平方 `r = q`。 -/
noncomputable def semiprimeOutside (N : ℕ) (I : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ p ∈ goldbachWindow N,
    if omega (N - p) = 2 ∧
        ¬ (Nat.minFac (N - p) ∈ I ∧
            Nat.minFac (N - p) < (N - p) / Nat.minFac (N - p))
      then w p else 0

lemma omega_pos_of_two_le {m : ℕ} (hm : 2 ≤ m) : 0 < omega m := by
  rcases Nat.eq_zero_or_pos (omega m) with h | h
  · exfalso
    have hm0 : m ≠ 0 := by omega
    have hm1 : m ≠ 1 := by omega
    exact hm1 ((omega_eq_zero_iff hm0).mp h)
  · exact h

lemma omega_eq_two_pos {m : ℕ} (h : omega m = 2) : 0 < m := by
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · simp at h
  · exact hpos

/-- `Ω ≤ 2` 的窗口权重恰好是素数余项与半素数余项之和。 -/
theorem oneTwoWeight_eq (N : ℕ) (w : ℕ → ℝ) :
    oneTwoWeight N w = primeRemainderWeight N w + semiprimeRemainderWeight N w := by
  unfold oneTwoWeight primeRemainderWeight semiprimeRemainderWeight
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  rw [goldbachWindow, Finset.mem_filter, Finset.mem_range] at hp
  obtain ⟨hpN, hpprime⟩ := hp
  have hm2 : 2 ≤ N - p := by omega
  have hpos : 0 < omega (N - p) := omega_pos_of_two_le hm2
  by_cases h1 : omega (N - p) = 1
  · have hp' : (N - p).Prime := omega_eq_one_iff.mp h1
    simp [hp', h1]
  · by_cases h2 : omega (N - p) = 2
    · have hp' : ¬ (N - p).Prime := by
        intro hpr
        have := omega_eq_one_iff.mpr hpr
        omega
      simp [hp', h2]
    · have hple : ¬ omega (N - p) ≤ 2 := by omega
      have hp' : ¬ (N - p).Prime := by
        intro hpr
        have := omega_eq_one_iff.mpr hpr
        omega
      simp [hple, hp', h2]

/-- 平衡组在 `p ≤ N-2` 窗口上的写法：与 `primeWindow` 上的过滤相同。 -/
theorem balancedWeight_eq_goldbach (N : ℕ) (I : Finset ℕ) (w : ℕ → ℝ) :
    balancedWeight N I w =
      ∑ p ∈ goldbachWindow N, if BalancedSemiprimeIn N I p then w p else 0 := by
  unfold balancedWeight
  rw [Finset.sum_filter]
  have hsub : goldbachWindow N ⊆ primeWindow N := by
    intro p hp
    rw [goldbachWindow, Finset.mem_filter, Finset.mem_range] at hp
    rw [primeWindow, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hp.2⟩
  have hzero : ∀ p ∈ primeWindow N, p ∉ goldbachWindow N →
      (if BalancedSemiprimeIn N I p then w p else 0) = 0 := by
    intro p hp hpg
    rw [primeWindow, Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨hpN, hpprime⟩ := hp
    have hB : ¬ BalancedSemiprimeIn N I p := by
      intro hbal
      apply hpg
      rw [goldbachWindow, Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, hpprime⟩
      have hm0 : 0 < N - p := hbal.1
      have homega : omega (N - p) = 2 := hbal.2.1
      have hm1 : N - p ≠ 1 := by
        intro h
        rw [h] at homega
        simp at homega
      omega
    simp [hB]
  exact (Finset.sum_subset hsub hzero).symm

/-- 半素数权重完整、不重叠地拆成平衡组与其余部分。 -/
theorem semiprime_eq_balanced_add_outside (N : ℕ) (I : Finset ℕ) (w : ℕ → ℝ) :
    semiprimeRemainderWeight N w =
      balancedWeight N I w + semiprimeOutside N I w := by
  rw [balancedWeight_eq_goldbach]
  unfold semiprimeRemainderWeight semiprimeOutside
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases h2 : omega (N - p) = 2
  · have hm0 : 0 < N - p := omega_eq_two_pos h2
    by_cases hcore : Nat.minFac (N - p) ∈ I ∧
        Nat.minFac (N - p) < (N - p) / Nat.minFac (N - p)
    · have hB : BalancedSemiprimeIn N I p := ⟨hm0, h2, hcore.1, hcore.2⟩
      have hout : ¬ (omega (N - p) = 2 ∧
          ¬ (Nat.minFac (N - p) ∈ I ∧
              Nat.minFac (N - p) < (N - p) / Nat.minFac (N - p))) := by
        intro h
        exact h.2 hcore
      rw [ite_eq_left h2, ite_eq_left hB, ite_eq_right hout]
      ring
    · have hB : ¬ BalancedSemiprimeIn N I p := by
        intro h
        exact hcore ⟨h.2.2.1, h.2.2.2⟩
      have hout : omega (N - p) = 2 ∧
          ¬ (Nat.minFac (N - p) ∈ I ∧
              Nat.minFac (N - p) < (N - p) / Nat.minFac (N - p)) := ⟨h2, hcore⟩
      rw [ite_eq_left h2, ite_eq_right hB, ite_eq_left hout]
      ring
  · have hB : ¬ BalancedSemiprimeIn N I p := by
      intro h
      exact h2 h.2.1
    have hout : ¬ (omega (N - p) = 2 ∧
        ¬ (Nat.minFac (N - p) ∈ I ∧
            Nat.minFac (N - p) < (N - p) / Nat.minFac (N - p))) := by
      intro h
      exact h2 h.1
    rw [ite_eq_right h2, ite_eq_right hB, ite_eq_right hout]
    ring

/-- **判定定理**：总权重下界 `L`、平衡组上界 `Ubal`、其余半素数上界 `Uout`
给出素数余项权重的下界 `L - Ubal - Uout`。 -/
theorem primeWeight_ge_of_bounds {N : ℕ} {I : Finset ℕ} {w : ℕ → ℝ}
    {L Ubal Uout : ℝ}
    (hL : L ≤ oneTwoWeight N w)
    (hbal : balancedWeight N I w ≤ Ubal)
    (hout : semiprimeOutside N I w ≤ Uout) :
    L - Ubal - Uout ≤ primeRemainderWeight N w := by
  have htotal := oneTwoWeight_eq N w
  have hdecomp := semiprime_eq_balanced_add_outside N I w
  have hprime : primeRemainderWeight N w =
      oneTwoWeight N w - semiprimeRemainderWeight N w := by
    rw [htotal]
    ring
  rw [hprime, hdecomp]
  linarith

/-- 每个完整 105 块的体积不超过 `48 = 2 · 4 · 6`。 -/
theorem sieveVolume_le_48 (N : ℕ) : sieveVolume N ≤ 48 := by
  unfold sieveVolume
  split_ifs <;> norm_num

/-- 固定 105 筛的单个 `r` 项。 -/
def fixedTerm (N r : ℕ) : ℕ :=
  min (candidateLength N r)
    (candidateLength N r / 105 * sieveVolume N +
      min (sieveVolume N) (candidateLength N r % 105) + 3)

/-- 当 `X_r ≥ 105` 时，105 筛界比候选数 `X_r` 至少小 `6`。 -/
theorem fixedTerm_le_sub_six {N r : ℕ} (hX : 105 ≤ candidateLength N r) :
    fixedTerm N r ≤ candidateLength N r - 6 := by
  classical
  have hV : sieveVolume N ≤ 48 := sieveVolume_le_48 N
  have hmin : min (sieveVolume N) (candidateLength N r % 105) ≤ 48 :=
    le_trans (min_le_left _ _) hV
  have hbound : candidateLength N r / 105 * sieveVolume N +
      min (sieveVolume N) (candidateLength N r % 105) + 3 ≤
      candidateLength N r / 105 * 48 + 51 := by
    have h1 : candidateLength N r / 105 * sieveVolume N ≤
        candidateLength N r / 105 * 48 := Nat.mul_le_mul_left _ hV
    omega
  have hk : 1 ≤ candidateLength N r / 105 :=
    (Nat.le_div_iff_mul_le (by norm_num : 0 < 105)).mpr (by simpa using hX)
  have hXk : 105 * (candidateLength N r / 105) ≤ candidateLength N r := by
    have := Nat.div_mul_le_self (candidateLength N r) 105
    simpa [mul_comm] using this
  have harith : candidateLength N r / 105 * 48 + 51 ≤ candidateLength N r - 6 := by
    generalize candidateLength N r / 105 = k at hk hXk ⊢
    omega
  unfold fixedTerm
  exact le_trans (min_le_right _ _) (le_trans hbound harith)

/-- 显式范围：`N ≥ 4R² + 210R + 2` 时，`[R,2R)` 中每个素数 `r` 的候选长度
至少为 `105`。 -/
theorem candidateLength_ge_105 {N R : ℕ} (hN : 4 * R ^ 2 + 210 * R + 2 ≤ N)
    {r : ℕ} (hr : r ∈ primeInterval R) : 105 ≤ candidateLength N r := by
  rw [primeInterval, Finset.mem_filter, Finset.mem_Ico] at hr
  obtain ⟨⟨hRr, hr2R⟩, hrprime⟩ := hr
  have hrpos : 0 < r := hrprime.pos
  have hleR : r ≤ 2 * R := by omega
  have hprod : r * (r + 105) ≤ 4 * R ^ 2 + 210 * R := by
    have h1 : r * (r + 105) ≤ (2 * R) * (2 * R + 105) := by
      apply Nat.mul_le_mul <;> omega
    have h2 : (2 * R) * (2 * R + 105) = 4 * R ^ 2 + 210 * R := by ring
    omega
  have hdiv : r + 105 ≤ (N - 2) / r := by
    rw [Nat.le_div_iff_mul_le hrpos]
    rw [mul_comm]
    omega
  unfold candidateLength
  omega

/-- **节省量**：在显式范围 `N ≥ 4R² + 210R + 2`、`R ≥ 11` 上，
固定 105 筛的右端逐项比候选数 `X_r` 至少小 `6`。 -/
theorem fixedSieve_saves_explicit (N R : ℕ) (_hR : 11 ≤ R)
    (hN : 4 * R ^ 2 + 210 * R + 2 ≤ N) :
    ∑ r ∈ primeInterval R, (fixedTerm N r : ℝ) ≤
      ∑ r ∈ primeInterval R, ((candidateLength N r - 6 : ℕ) : ℝ) := by
  apply Finset.sum_le_sum
  intro r hr
  have hX : 105 ≤ candidateLength N r := candidateLength_ge_105 hN hr
  exact_mod_cast fixedTerm_le_sub_six (N := N) (r := r) hX

/-- **把固定筛界代入判定定理**：单位权下，素数余项权重至少是
`L - (Σ fixedTerm + 窗口大小)`。 -/
theorem primeWeight_ge_of_fixedSieve (N R : ℕ) (hR : 11 ≤ R)
    (hN : (2 * R) ^ 2 ≤ N) (L : ℝ) (hL : L ≤ oneTwoWeight N (fun _ => 1)) :
    L - ((∑ r ∈ primeInterval R, (fixedTerm N r : ℝ)) +
        (goldbachWindow N).card) ≤ primeRemainderWeight N (fun _ => 1) := by
  rw [← sub_sub]
  apply primeWeight_ge_of_bounds (I := primeInterval R) (w := fun _ => 1)
  · exact hL
  · have h := fixedSieve_bound N R hR hN
    rw [balancedWeight_eq_groupedWeight]
    simpa [fixedTerm] using h
  · calc semiprimeOutside N (primeInterval R) (fun _ => 1)
        ≤ ∑ _p ∈ goldbachWindow N, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro p _
          split_ifs <;> norm_num
      _ = (goldbachWindow N).card := by simp

/-- **正性判据**：若总权重下界 `L` 严格大于“固定 105 筛界 + 窗口大小”，
则素数余项权重为正。挡住正性的项在前提中就是 `Σ fixedTerm + |窗口|`；
其中 `|窗口|` 是平衡组外半素数的平凡上界。 -/
theorem primeWeight_pos_of_gap (N R : ℕ) (hR : 11 ≤ R)
    (hN : (2 * R) ^ 2 ≤ N) (L : ℝ)
    (hL : L ≤ oneTwoWeight N (fun _ => 1))
    (hgap : (∑ r ∈ primeInterval R, (fixedTerm N r : ℝ)) +
      (goldbachWindow N).card < L) :
    0 < primeRemainderWeight N (fun _ => 1) := by
  have h := primeWeight_ge_of_fixedSieve N R hR hN L hL
  linarith

end FormalDerivativeParity
