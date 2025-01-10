import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# 一般数域的高度界：有限位点权重被范数控制

`NumberFieldLogDefect.lean` 里的积公式与权重高度界只对 `ℚ` 成立：

`log n = Σ_p v_p(n) log p`，`M_w(N) ≤ C log N`。

本文件把它们升级到任意数域 `K`。两条精确分解是 Mathlib 已有积公式的直接
对数化：

* 无穷位点：`Σ_w mult(w) · log(w x) = log |N_{K/ℚ} x|`；
* 有限位点：`Σᶠ_v log(v x) = - log |N_{K/ℚ} x|`。

由此得到一般数域的权重高度界：若 `x ≠ 0` 且在所有有限位点整（`v x ≤ 1`，
例如 `x ∈ 𝓞 K`），权重满足 `|c v| ≤ C`，则

`|Σᶠ_v c v · log(v x)| ≤ C · log |N_{K/ℚ} x|`。

这与 `ℚ` 版 `M_w(N) ≤ C log N` 同型：`N` 被范数取代，权重成本仍被高度
（这里是范数的对数）控制。条件性排除里剩下的输入（radical 与高度的比较）
不因换域而消失。

依赖：`NumberField.FinitePlace.prod_eq_inv_abs_norm`（有限位点积等于范数
的逆）与 `InfinitePlace.prod_eq_abs_norm`（无穷位点积等于范数）。
本文件的贡献是对数形式与加权界。
-/

namespace FormalDerivative

open scoped BigOperators
open NumberField

section GeneralNumberField

variable {K : Type*} [Field K] [NumberField K]

/-- 无穷位点的精确分解：archimedean 权重之和等于 `log |N_{K/ℚ} x|`。 -/
theorem infinitePlace_log_sum_eq_log_norm {x : K} (hx : x ≠ 0) :
    ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w x) =
      Real.log |(Algebra.norm ℚ x : ℝ)| := by
  have hpos : ∀ w : InfinitePlace K, (0 : ℝ) < w x := fun w =>
    InfinitePlace.pos_iff.mpr hx
  have h := congrArg Real.log (InfinitePlace.prod_eq_abs_norm (K := K) x)
  rw [Real.log_prod (fun w _ => pow_ne_zero (w.mult) (ne_of_gt (hpos w)))] at h
  simpa only [Real.log_pow, Rat.cast_abs] using h

/-- 有限位点的精确分解：`∑ᶠ_v log (v x) = - log |N_{K/ℚ} x|`。 -/
theorem finitePlace_log_sum_eq_neg_log_norm {x : K} (hx : x ≠ 0) :
    ∑ᶠ v : FinitePlace K, Real.log (v x) = -Real.log |(Algebra.norm ℚ x : ℝ)| := by
  have hpos : ∀ v : FinitePlace K, (0 : ℝ) < v x := fun v =>
    FinitePlace.pos_iff.mpr hx
  have h := congrArg Real.log (FinitePlace.prod_eq_inv_abs_norm (K := K) hx)
  rw [Real.log_finprod hpos, Rat.cast_inv, Rat.cast_abs, Real.log_inv] at h
  simpa using h

/-- 一般数域的积公式（对数形式）：archimedean 与有限位点两项之和为零。 -/
theorem prod_formula_log {x : K} (hx : x ≠ 0) :
    (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w x)) +
      ∑ᶠ v : FinitePlace K, Real.log (v x) = 0 := by
  rw [infinitePlace_log_sum_eq_log_norm hx, finitePlace_log_sum_eq_neg_log_norm hx]
  ring

/-- **一般数域的权重高度界**：若 `x ≠ 0`、所有有限位点满足 `v x ≤ 1`，
权重满足 `|c v| ≤ C`，则

`|∑ᶠ_v c v · log (v x)| ≤ C · log |N_{K/ℚ} x|`。

`ℚ` 版 `M_w(N) ≤ C log N` 是它在 `K = ℚ` 的投影；这里范数取代了 `N`。 -/
theorem finitePlace_weighted_log_sum_le {x : K} (hx : x ≠ 0)
    {c : FinitePlace K → ℝ} {C : ℝ} (hc : ∀ v, |c v| ≤ C)
    (hint : ∀ v : FinitePlace K, v x ≤ 1) :
    |∑ᶠ v : FinitePlace K, c v * Real.log (v x)| ≤
      C * Real.log |(Algebra.norm ℚ x : ℝ)| := by
  classical
  let s : Finset (FinitePlace K) := (FinitePlace.hasFiniteMulSupport hx).toFinset
  have hmem : ∀ v : FinitePlace K, v ∈ s ↔ v x ≠ 1 := fun v =>
    (FinitePlace.hasFiniteMulSupport hx).mem_toFinset
  have hsuppW : Function.support (fun v : FinitePlace K => c v * Real.log (v x)) ⊆ s := by
    intro v hv
    rw [Finset.mem_coe, hmem]
    intro hv1
    exact hv (by simp [hv1])
  have hsuppL : Function.support (fun v : FinitePlace K => Real.log (v x)) ⊆ s := by
    intro v hv
    rw [Finset.mem_coe, hmem]
    intro hv1
    exact hv (by simp [hv1])
  have hlog_nonpos : ∀ v ∈ s, Real.log (v x) ≤ 0 := by
    intro v _
    exact Real.log_nonpos (le_of_lt (FinitePlace.pos_iff.mpr hx)) (hint v)
  have htotal : ∑ v ∈ s, Real.log (v x) = -Real.log |(Algebra.norm ℚ x : ℝ)| := by
    rw [← finsum_eq_sum_of_support_subset (fun v : FinitePlace K => Real.log (v x)) hsuppL]
    exact finitePlace_log_sum_eq_neg_log_norm hx
  rw [finsum_eq_sum_of_support_subset
    (fun v : FinitePlace K => c v * Real.log (v x)) hsuppW]
  calc |∑ v ∈ s, c v * Real.log (v x)|
      ≤ ∑ v ∈ s, |c v * Real.log (v x)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ v ∈ s, |c v| * |Real.log (v x)| := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [abs_mul]
    _ ≤ ∑ v ∈ s, C * |Real.log (v x)| := by
        refine Finset.sum_le_sum fun v _ => ?_
        exact mul_le_mul_of_nonneg_right (hc v) (abs_nonneg _)
    _ = C * ∑ v ∈ s, |Real.log (v x)| := by rw [Finset.mul_sum]
    _ = C * ∑ v ∈ s, -Real.log (v x) := by
        congr 1
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [abs_of_nonpos (hlog_nonpos v hv)]
    _ = C * Real.log |(Algebra.norm ℚ x : ℝ)| := by
        rw [Finset.sum_neg_distrib, htotal]
        ring

end GeneralNumberField

end FormalDerivative
