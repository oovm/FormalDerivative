import FormalDerivativeSchanuel.SixExponentials.SixExpUpperCombined
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# 六指数定理：参数渐近的三个工具

第三十三个逻辑块：第 3.4 步参数代入所需的初等估计。

* `log_factorial_le`：\(\log N!\le N\log N\)；
* `exists_log_gt`：对数无界，可以取到任意大的 `log k`；
* `no_two_sided_bound`：幂增长的下界与「\(-\frac12k^{12}\log k\)」型上界
  不能同时成立，这是把第 3.2 步下界与第 3.3 步上界对撞的抽象形式。

参数取 \(D=k^3\)、\(S=k^2\)，于是 \(N=D^2=k^6\)、\(S^3=N\) 且
\(2LT_0/N=O(k^{-1})\)，负主项为 \(-\frac12k^{12}\log k=-\frac16D^4\log D\)，
下界的量级是 \(O(k^{11})=O(D^{11/3})\)。
-/

open Finset

namespace FormalDerivativeSchanuel
namespace SixExponentials

/-- `log N! ≤ N log N`（`N ≥ 1`）。 -/
theorem log_factorial_le {N : ℕ} (hN : 1 ≤ N) :
    Real.log (Nat.factorial N : ℝ) ≤ (N : ℝ) * Real.log (N : ℝ) := by
  rw [← Real.sum_log_add_one_eq_log_factorial N]
  calc
    ∑ k ∈ Finset.range N, Real.log ((k : ℝ) + 1)
        ≤ ∑ _k ∈ Finset.range N, Real.log (N : ℝ) := by
      refine Finset.sum_le_sum fun k hk => ?_
      refine Real.log_le_log (by positivity) ?_
      have hlt : k + 1 ≤ N := by
        have := Finset.mem_range.mp hk
        omega
      exact_mod_cast hlt
    _ = (N : ℝ) * Real.log (N : ℝ) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- 对数无界：对任意 `B` 存在阈值 `K ≥ 2`，其后所有 `k` 都满足 `B < log k`。 -/
theorem exists_log_gt {B : ℝ} :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ k : ℕ, K ≤ k → B < Real.log (k : ℝ) := by
  have h : ∀ᶠ x : ℝ in Filter.atTop, B < Real.log x :=
    Real.tendsto_log_atTop.eventually (Filter.eventually_gt_atTop B)
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.1 h
  refine ⟨max ⌈a⌉₊ 2, le_max_right _ _, fun k hk => ?_⟩
  have h1 : a ≤ (k : ℝ) := by
    have h2 : a ≤ (⌈a⌉₊ : ℝ) := Nat.le_ceil a
    have h3 : ((⌈a⌉₊ : ℕ) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast le_trans (le_max_left ⌈a⌉₊ 2) hk
    linarith
  exact ha _ h1

/-- 幂型下界与负对数主项上界不能同时成立。 -/
theorem no_two_sided_bound {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ z : ℝ,
      -(C₁ * (k : ℝ) ^ 11) ≤ z →
      z ≤ C₂ * (k : ℝ) ^ 12 - (1 / 2) * (k : ℝ) ^ 12 * Real.log (k : ℝ) → False := by
  obtain ⟨K, -, hK⟩ := exists_log_gt (B := 2 * C₁ + 2 * C₂ + 2)
  refine ⟨max K 2, fun k hk z h1 h2 => ?_⟩
  have hkK : K ≤ k := le_trans (le_max_left K 2) hk
  have hk2 : 2 ≤ k := le_trans (le_max_right K 2) hk
  have hlog : 2 * C₁ + 2 * C₂ + 2 < Real.log (k : ℝ) := hK k hkK
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  -- 合并两侧估计
  have hmain : (1 / 2) * (k : ℝ) ^ 12 * Real.log (k : ℝ) ≤
      C₁ * (k : ℝ) ^ 11 + C₂ * (k : ℝ) ^ 12 := by linarith
  have hpow : (0 : ℝ) < (k : ℝ) ^ 11 := pow_pos hk0 _
  -- 化归为 `(1/2) k log k ≤ C₁ + C₂ k`
  have hstep1 : (1 / 2) * (k : ℝ) * Real.log (k : ℝ) ≤ C₁ + C₂ * (k : ℝ) := by
    have hfac : C₁ * (k : ℝ) ^ 11 + C₂ * (k : ℝ) ^ 12 =
        (k : ℝ) ^ 11 * (C₁ + C₂ * (k : ℝ)) := by ring
    have hlhs : (1 / 2) * (k : ℝ) ^ 12 * Real.log (k : ℝ) =
        (k : ℝ) ^ 11 * ((1 / 2) * (k : ℝ) * Real.log (k : ℝ)) := by ring
    rw [hfac, hlhs] at hmain
    exact (mul_le_mul_iff_of_pos_left hpow).mp hmain
  -- 再除以 `k`
  have hstep2 : (1 / 2) * Real.log (k : ℝ) ≤ C₁ / (k : ℝ) + C₂ := by
    have hmul : (k : ℝ) * ((1 / 2) * Real.log (k : ℝ)) ≤ C₁ + C₂ * (k : ℝ) := by
      nlinarith [hstep1]
    have hC₁ : (C₁ / (k : ℝ)) * (k : ℝ) = C₁ := by
      field_simp
    have htarget : ((1 / 2) * Real.log (k : ℝ)) * (k : ℝ) ≤
        (C₁ / (k : ℝ) + C₂) * (k : ℝ) := by
      nlinarith [hmul, hC₁]
    exact (mul_le_mul_iff_of_pos_right hk0).mp htarget
  have hC₁t : C₁ / (k : ℝ) ≤ C₁ := by
    rw [div_le_iff₀ hk0]
    nlinarith [hC₁, hk1]
  linarith

end SixExponentials
end FormalDerivativeSchanuel
