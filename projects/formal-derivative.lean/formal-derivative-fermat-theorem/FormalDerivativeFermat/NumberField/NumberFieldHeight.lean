import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Tactic

import FormalDerivativeFermat.NumberField.NumberFieldLogDefect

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

/-! ## 任意元素的权重界：分子与分母各付一次高度

`finitePlace_weighted_log_sum_le` 要求 `v x ≤ 1`（有限位点整）。任意
`x = a / b`（`a, b ∈ 𝓞 K`）可以拆成两个代数整数：

`log(v x) = log(v a) - log(v b)`，

于是权重界变成 `C · (log |N a| + log |N b|)`。这正是 `ℚ` 版
`|ℓ(q)| ≤ C (log a + log b)` 的一般数域形式。 -/

section RationalElement

variable {K : Type*} [Field K] [NumberField K]

/-- 代数整数在所有有限位点取值不超过 `1`。 -/
theorem finitePlace_apply_le_one (a : 𝓞 K) (v : FinitePlace K) : v (a : K) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq v (a : K)]
  simpa [RingOfIntegers.coe_eq_algebraMap] using
    FinitePlace.norm_le_one (K := K) (v := v.maximalIdeal) a

/-- 代数整数的有限位点权重界。 -/
theorem finitePlace_weighted_log_sum_int_le {a : 𝓞 K} (ha : a ≠ 0)
    {c : FinitePlace K → ℝ} {C : ℝ} (hc : ∀ v, |c v| ≤ C) :
    |∑ᶠ v : FinitePlace K, c v * Real.log (v (a : K))| ≤
      C * Real.log |(Algebra.norm ℚ (a : K) : ℝ)| :=
  finitePlace_weighted_log_sum_le (RingOfIntegers.coe_ne_zero_iff.mpr ha) hc
    (fun v => finitePlace_apply_le_one a v)

/-- **任意元素的权重高度界**：`a, b ∈ 𝓞 K` 非零时

`|∑ᶠ_v c v · log (v (a/b))| ≤ C · (log |N a| + log |N b|)`。 -/
theorem finitePlace_weighted_log_sum_div_le {a b : 𝓞 K} (ha : a ≠ 0) (hb : b ≠ 0)
    {c : FinitePlace K → ℝ} {C : ℝ} (hc : ∀ v, |c v| ≤ C) :
    |∑ᶠ v : FinitePlace K, c v * Real.log (v ((a : K) / (b : K)))| ≤
      C * (Real.log |(Algebra.norm ℚ (a : K) : ℝ)| +
        Real.log |(Algebra.norm ℚ (b : K) : ℝ)|) := by
  classical
  have haK : (a : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr ha
  have hbK : (b : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hb
  let sa : Finset (FinitePlace K) := (FinitePlace.hasFiniteMulSupport_int ha).toFinset
  let sb : Finset (FinitePlace K) := (FinitePlace.hasFiniteMulSupport_int hb).toFinset
  let s : Finset (FinitePlace K) := sa ∪ sb
  have hsa : ∀ v : FinitePlace K, v ∈ sa ↔ v (a : K) ≠ 1 := fun v =>
    (FinitePlace.hasFiniteMulSupport_int ha).mem_toFinset
  have hsb : ∀ v : FinitePlace K, v ∈ sb ↔ v (b : K) ≠ 1 := fun v =>
    (FinitePlace.hasFiniteMulSupport_int hb).mem_toFinset
  have hs : ∀ v : FinitePlace K, v ∈ s ↔ v (a : K) ≠ 1 ∨ v (b : K) ≠ 1 := by
    intro v
    rw [Finset.mem_union, hsa, hsb]
  have hlog : ∀ v : FinitePlace K, Real.log (v ((a : K) / (b : K))) =
      Real.log (v (a : K)) - Real.log (v (b : K)) := by
    intro v
    rw [map_div₀, Real.log_div (ne_of_gt (FinitePlace.pos_iff.mpr haK))
      (ne_of_gt (FinitePlace.pos_iff.mpr hbK))]
  have hsuppX : Function.support
      (fun v : FinitePlace K => c v * Real.log (v ((a : K) / (b : K)))) ⊆ s := by
    intro v hv
    rw [Finset.mem_coe, hs]
    by_contra hcon
    push Not at hcon
    exact hv (by simp [hcon.1, hcon.2])
  have hsuppA : Function.support
      (fun v : FinitePlace K => c v * Real.log (v (a : K))) ⊆ s := by
    intro v hv
    rw [Finset.mem_coe, hs]
    left
    intro h1
    exact hv (by simp [h1])
  have hsuppB : Function.support
      (fun v : FinitePlace K => c v * Real.log (v (b : K))) ⊆ s := by
    intro v hv
    rw [Finset.mem_coe, hs]
    right
    intro h1
    exact hv (by simp [h1])
  have hbndA : |∑ v ∈ s, c v * Real.log (v (a : K))| ≤
      C * Real.log |(Algebra.norm ℚ (a : K) : ℝ)| := by
    rw [← finsum_eq_sum_of_support_subset
      (fun v : FinitePlace K => c v * Real.log (v (a : K))) hsuppA]
    exact finitePlace_weighted_log_sum_int_le ha hc
  have hbndB : |∑ v ∈ s, c v * Real.log (v (b : K))| ≤
      C * Real.log |(Algebra.norm ℚ (b : K) : ℝ)| := by
    rw [← finsum_eq_sum_of_support_subset
      (fun v : FinitePlace K => c v * Real.log (v (b : K))) hsuppB]
    exact finitePlace_weighted_log_sum_int_le hb hc
  have hsplit : ∑ v ∈ s, c v * Real.log (v ((a : K) / (b : K))) =
      ∑ v ∈ s, c v * Real.log (v (a : K)) -
        ∑ v ∈ s, c v * Real.log (v (b : K)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hlog v, mul_sub]
  calc |∑ᶠ v : FinitePlace K, c v * Real.log (v ((a : K) / (b : K)))|
      = |∑ v ∈ s, c v * Real.log (v ((a : K) / (b : K)))| := by
        rw [finsum_eq_sum_of_support_subset
          (fun v : FinitePlace K => c v * Real.log (v ((a : K) / (b : K)))) hsuppX]
    _ = |∑ v ∈ s, c v * Real.log (v (a : K)) -
          ∑ v ∈ s, c v * Real.log (v (b : K))| := by rw [hsplit]
    _ ≤ |∑ v ∈ s, c v * Real.log (v (a : K))| +
          |∑ v ∈ s, c v * Real.log (v (b : K))| := by
        simpa [sub_eq_add_neg] using abs_add_le (∑ v ∈ s, c v * Real.log (v (a : K)))
          (-(∑ v ∈ s, c v * Real.log (v (b : K))))
    _ ≤ C * Real.log |(Algebra.norm ℚ (a : K) : ℝ)| +
          C * Real.log |(Algebra.norm ℚ (b : K) : ℝ)| := add_le_add hbndA hbndB
    _ = C * (Real.log |(Algebra.norm ℚ (a : K) : ℝ)| +
          Real.log |(Algebra.norm ℚ (b : K) : ℝ)|) := by ring

end RationalElement

/-! ## 高度：`L¹` 质量的一半

定义绝对对数高度

`h x = Σ_∞ mult(w) max(log(w x), 0) + Σᶠ_v max(log(v x), 0)`。

积公式给出 `Σ_∞ mult(w) log(w x) + Σᶠ_v log(v x) = 0`，于是

`2 h x = Σ_∞ mult(w) |log(w x)| + Σᶠ_v |log(v x)|`。

这使任意有界位点权重都被高度控制：`|Σᶠ_v c v log(v x)| ≤ C · 2 h x`。
与 `ℚ` 版 `M_w(N) ≤ C log N` 相比，整性假设消失了，代价是右端换成
`2C h x`。这是数域侧"权重的总质量被高度钉死"的完整形式。 -/

section Height

variable {K : Type*} [Field K] [NumberField K]

/-- 绝对对数高度：`h x = Σ_∞ mult(w) max(log(w x), 0) + Σᶠ_v max(log(v x), 0)`。 -/
noncomputable def height (x : K) : ℝ :=
  (∑ w : InfinitePlace K, (w.mult : ℝ) * max (Real.log (w x)) 0) +
    ∑ᶠ v : FinitePlace K, max (Real.log (v x)) 0

/-- `|t| = max t 0 + max (-t) 0`。 -/
theorem abs_eq_max_zero_add_max_neg_zero (t : ℝ) :
    |t| = max t 0 + max (-t) 0 := by
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith : -t ≤ 0)]
    ring
  · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith : (0 : ℝ) ≤ -t)]
    ring

/-- `max (-t) 0 = max t 0 - t`。 -/
theorem max_neg_zero_eq_max_zero_sub (t : ℝ) : max (-t) 0 = max t 0 - t := by
  rcases le_total 0 t with h | h
  · rw [max_eq_left h, max_eq_right (by linarith : -t ≤ 0)]
    ring
  · rw [max_eq_right h, max_eq_left (by linarith : (0 : ℝ) ≤ -t)]
    ring

/-- **高度的 `L¹` 形式**：`2 h x` 等于所有位点上 `|log|` 的和。 -/
theorem two_mul_height_eq {x : K} (hx : x ≠ 0) :
    2 * height x =
      (∑ w : InfinitePlace K, (w.mult : ℝ) * |Real.log (w x)|) +
        ∑ᶠ v : FinitePlace K, |Real.log (v x)| := by
  classical
  have hinf : ∑ w : InfinitePlace K, (w.mult : ℝ) * |Real.log (w x)| =
      2 * (∑ w : InfinitePlace K, (w.mult : ℝ) * max (Real.log (w x)) 0) -
        ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w x) := by
    have h1 : ∑ w : InfinitePlace K, (w.mult : ℝ) * |Real.log (w x)| =
        ∑ w : InfinitePlace K, (w.mult : ℝ) * max (Real.log (w x)) 0 +
          ∑ w : InfinitePlace K, (w.mult : ℝ) * max (-(Real.log (w x))) 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun w _ => by
        rw [abs_eq_max_zero_add_max_neg_zero, mul_add]
    have h2 : ∑ w : InfinitePlace K, (w.mult : ℝ) * max (-(Real.log (w x))) 0 =
        ∑ w : InfinitePlace K, (w.mult : ℝ) * max (Real.log (w x)) 0 -
          ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w x) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun w _ => by
        rw [max_neg_zero_eq_max_zero_sub, mul_sub]
    rw [h1, h2]
    ring
  let s : Finset (FinitePlace K) := (FinitePlace.hasFiniteMulSupport hx).toFinset
  have hmem : ∀ v : FinitePlace K, v ∈ s ↔ v x ≠ 1 := fun v =>
    (FinitePlace.hasFiniteMulSupport hx).mem_toFinset
  have hsupp_log : Function.support (fun v : FinitePlace K => Real.log (v x)) ⊆ s := by
    intro v hv
    rw [Finset.mem_coe, hmem]
    intro hv1
    exact hv (by simp [hv1])
  have hsupp_abs : Function.support (fun v : FinitePlace K => |Real.log (v x)|) ⊆ s := by
    intro v hv
    rw [Finset.mem_coe, hmem]
    intro hv1
    exact hv (by simp [hv1])
  have hsupp_max : Function.support (fun v : FinitePlace K => max (Real.log (v x)) 0) ⊆ s := by
    intro v hv
    rw [Finset.mem_coe, hmem]
    intro hv1
    exact hv (by simp [hv1])
  have hfin : ∑ᶠ v : FinitePlace K, |Real.log (v x)| =
      2 * (∑ᶠ v : FinitePlace K, max (Real.log (v x)) 0) -
        ∑ᶠ v : FinitePlace K, Real.log (v x) := by
    rw [finsum_eq_sum_of_support_subset (fun v : FinitePlace K => |Real.log (v x)|) hsupp_abs,
      finsum_eq_sum_of_support_subset
        (fun v : FinitePlace K => max (Real.log (v x)) 0) hsupp_max,
      finsum_eq_sum_of_support_subset (fun v : FinitePlace K => Real.log (v x)) hsupp_log]
    have h1 : ∑ v ∈ s, |Real.log (v x)| =
        ∑ v ∈ s, max (Real.log (v x)) 0 + ∑ v ∈ s, max (-(Real.log (v x))) 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => abs_eq_max_zero_add_max_neg_zero _
    have h2 : ∑ v ∈ s, max (-(Real.log (v x))) 0 =
        ∑ v ∈ s, max (Real.log (v x)) 0 - ∑ v ∈ s, Real.log (v x) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun v _ => max_neg_zero_eq_max_zero_sub _
    rw [h1, h2]
    ring
  have hprod := prod_formula_log hx
  unfold height
  rw [hinf, hfin]
  linarith

/-- **任意元素的权重高度界**：无需整性假设，

`|Σᶠ_v c v · log(v x)| ≤ C · 2 h x`（`C ≥ 0`）。 -/
theorem finitePlace_weighted_log_sum_le_height {x : K} (hx : x ≠ 0)
    {c : FinitePlace K → ℝ} {C : ℝ} (hC : 0 ≤ C) (hc : ∀ v, |c v| ≤ C) :
    |∑ᶠ v : FinitePlace K, c v * Real.log (v x)| ≤ C * (2 * height x) := by
  classical
  have hnonneg : 0 ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * |Real.log (w x)| :=
    Finset.sum_nonneg fun w _ => mul_nonneg (by positivity) (abs_nonneg _)
  have habs_le : (∑ᶠ v : FinitePlace K, |Real.log (v x)|) ≤ 2 * height x := by
    have h := two_mul_height_eq hx
    linarith
  let s : Finset (FinitePlace K) := (FinitePlace.hasFiniteMulSupport hx).toFinset
  have hmem : ∀ v : FinitePlace K, v ∈ s ↔ v x ≠ 1 := fun v =>
    (FinitePlace.hasFiniteMulSupport hx).mem_toFinset
  have hsuppW : Function.support (fun v : FinitePlace K => c v * Real.log (v x)) ⊆ s := by
    intro v hv
    rw [Finset.mem_coe, hmem]
    intro hv1
    exact hv (by simp [hv1])
  have hsupp_abs : Function.support (fun v : FinitePlace K => |Real.log (v x)|) ⊆ s := by
    intro v hv
    rw [Finset.mem_coe, hmem]
    intro hv1
    exact hv (by simp [hv1])
  rw [finsum_eq_sum_of_support_subset
    (fun v : FinitePlace K => c v * Real.log (v x)) hsuppW]
  have hstep : |∑ v ∈ s, c v * Real.log (v x)| ≤
      C * ∑ v ∈ s, |Real.log (v x)| := by
    calc |∑ v ∈ s, c v * Real.log (v x)|
        ≤ ∑ v ∈ s, |c v * Real.log (v x)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ v ∈ s, |c v| * |Real.log (v x)| := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [abs_mul]
      _ ≤ ∑ v ∈ s, C * |Real.log (v x)| := by
          refine Finset.sum_le_sum fun v _ => ?_
          exact mul_le_mul_of_nonneg_right (hc v) (abs_nonneg _)
      _ = C * ∑ v ∈ s, |Real.log (v x)| := by rw [Finset.mul_sum]
  have hsum_eq : ∑ v ∈ s, |Real.log (v x)| = ∑ᶠ v : FinitePlace K, |Real.log (v x)| := by
    rw [finsum_eq_sum_of_support_subset (fun v : FinitePlace K => |Real.log (v x)|) hsupp_abs]
  rw [hsum_eq] at hstep
  calc |∑ v ∈ s, c v * Real.log (v x)|
      ≤ C * ∑ᶠ v : FinitePlace K, |Real.log (v x)| := hstep
    _ ≤ C * (2 * height x) := mul_le_mul_of_nonneg_left habs_le hC

/-! ### 高度的基本性质

乘积的次加性、幂的乘性、取逆不变。它们都从 `L¹` 形式直接读出；
幂的乘性还说明 `h(x^n) = n h(x)`，这是费马三元组上高度记账的第一步。 -/

/-- `max (t₁ + t₂) 0 ≤ max t₁ 0 + max t₂ 0`。 -/
theorem max_add_zero_le (t₁ t₂ : ℝ) : max (t₁ + t₂) 0 ≤ max t₁ 0 + max t₂ 0 := by
  refine max_le ?_ ?_
  · linarith [le_max_left t₁ 0, le_max_left t₂ 0]
  · linarith [le_max_right t₁ 0, le_max_right t₂ 0]

/-- `max (n * t) 0 = n * max t 0`（`n : ℕ`）。 -/
theorem max_natCast_mul_zero (n : ℕ) (t : ℝ) :
    max ((n : ℝ) * t) 0 = (n : ℝ) * max t 0 := by
  rcases le_total 0 t with h | h
  · rw [max_eq_left (mul_nonneg (Nat.cast_nonneg n) h), max_eq_left h]
  · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) h),
      max_eq_right h, mul_zero]

/-- **幂的乘性**：`h(x^n) = n h(x)`。 -/
theorem height_pow {x : K} (hx : x ≠ 0) (n : ℕ) :
    height (x ^ n) = (n : ℝ) * height x := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    simp [height]
  have hxn : x ^ n ≠ 0 := pow_ne_zero n hx
  have h2n := two_mul_height_eq hxn
  have h2 := two_mul_height_eq hx
  have hpoint_inf : ∀ w : InfinitePlace K,
      Real.log (w (x ^ n)) = (n : ℝ) * Real.log (w x) := by
    intro w
    rw [map_pow, Real.log_pow]
  have hpoint_fin : ∀ v : FinitePlace K,
      Real.log (v (x ^ n)) = (n : ℝ) * Real.log (v x) := by
    intro v
    rw [map_pow, Real.log_pow]
  have hinf : (∑ w : InfinitePlace K, (w.mult : ℝ) * |Real.log (w (x ^ n))|) =
      (n : ℝ) * ∑ w : InfinitePlace K, (w.mult : ℝ) * |Real.log (w x)| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hpoint_inf w, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    ring
  let s : Finset (FinitePlace K) := (FinitePlace.hasFiniteMulSupport hx).toFinset
  have hmem : ∀ v : FinitePlace K, v ∈ s ↔ v x ≠ 1 := fun v =>
    (FinitePlace.hasFiniteMulSupport hx).mem_toFinset
  have hsupp_pow : Function.support (fun v : FinitePlace K => |Real.log (v (x ^ n))|) ⊆ s := by
    intro v hv
    rw [Finset.mem_coe, hmem]
    intro hv1
    have hzero : |Real.log (v (x ^ n))| = 0 := by
      rw [hpoint_fin v, hv1, Real.log_one, mul_zero, abs_zero]
    exact hv hzero
  have hsupp : Function.support (fun v : FinitePlace K => |Real.log (v x)|) ⊆ s := by
    intro v hv
    rw [Finset.mem_coe, hmem]
    intro hv1
    exact hv (by simp [hv1])
  have hfin : (∑ᶠ v : FinitePlace K, |Real.log (v (x ^ n))|) =
      (n : ℝ) * ∑ᶠ v : FinitePlace K, |Real.log (v x)| := by
    rw [finsum_eq_sum_of_support_subset
        (fun v : FinitePlace K => |Real.log (v (x ^ n))|) hsupp_pow,
      finsum_eq_sum_of_support_subset (fun v : FinitePlace K => |Real.log (v x)|) hsupp]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hpoint_fin v, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
  have hmain : 2 * height (x ^ n) = (n : ℝ) * (2 * height x) := by
    rw [h2n, h2, hinf, hfin]
    ring
  linarith

/-- **取逆不变**：`h(x⁻¹) = h(x)`。 -/
theorem height_inv {x : K} (hx : x ≠ 0) : height x⁻¹ = height x := by
  have hx' : x⁻¹ ≠ 0 := inv_ne_zero hx
  have h2a := two_mul_height_eq hx'
  have h2b := two_mul_height_eq hx
  have hpoint_inf : ∀ w : InfinitePlace K, Real.log (w x⁻¹) = -Real.log (w x) := by
    intro w
    rw [map_inv₀, Real.log_inv]
  have hpoint_fin : ∀ v : FinitePlace K, Real.log (v x⁻¹) = -Real.log (v x) := by
    intro v
    rw [map_inv₀, Real.log_inv]
  have hinf : (∑ w : InfinitePlace K, (w.mult : ℝ) * |Real.log (w x⁻¹)|) =
      ∑ w : InfinitePlace K, (w.mult : ℝ) * |Real.log (w x)| := by
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hpoint_inf w, abs_neg]
  have hfin : (∑ᶠ v : FinitePlace K, |Real.log (v x⁻¹)|) =
      ∑ᶠ v : FinitePlace K, |Real.log (v x)| := by
    refine finsum_congr fun v => ?_
    rw [hpoint_fin v, abs_neg]
  have hmain : 2 * height x⁻¹ = 2 * height x := by
    rw [h2a, h2b, hinf, hfin]
  linarith

/-- **乘积的次加性**：`h(x y) ≤ h(x) + h(y)`。 -/
theorem height_mul_le {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    height (x * y) ≤ height x + height y := by
  classical
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  have hpoint_inf : ∀ w : InfinitePlace K,
      Real.log (w (x * y)) = Real.log (w x) + Real.log (w y) := by
    intro w
    rw [map_mul, Real.log_mul (ne_of_gt (InfinitePlace.pos_iff.mpr hx))
      (ne_of_gt (InfinitePlace.pos_iff.mpr hy))]
  have hpoint_fin : ∀ v : FinitePlace K,
      Real.log (v (x * y)) = Real.log (v x) + Real.log (v y) := by
    intro v
    rw [map_mul, Real.log_mul (ne_of_gt (FinitePlace.pos_iff.mpr hx))
      (ne_of_gt (FinitePlace.pos_iff.mpr hy))]
  have hinf : (∑ w : InfinitePlace K, (w.mult : ℝ) * max (Real.log (w (x * y))) 0) ≤
      ∑ w : InfinitePlace K, (w.mult : ℝ) * max (Real.log (w x)) 0 +
        ∑ w : InfinitePlace K, (w.mult : ℝ) * max (Real.log (w y)) 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [hpoint_inf w]
    calc (w.mult : ℝ) * max (Real.log (w x) + Real.log (w y)) 0
        ≤ (w.mult : ℝ) * (max (Real.log (w x)) 0 + max (Real.log (w y)) 0) :=
          mul_le_mul_of_nonneg_left (max_add_zero_le _ _) (by positivity)
      _ = (w.mult : ℝ) * max (Real.log (w x)) 0 +
            (w.mult : ℝ) * max (Real.log (w y)) 0 := by ring
  let sx : Finset (FinitePlace K) := (FinitePlace.hasFiniteMulSupport hx).toFinset
  let sy : Finset (FinitePlace K) := (FinitePlace.hasFiniteMulSupport hy).toFinset
  let s : Finset (FinitePlace K) := sx ∪ sy
  have hmemx : ∀ v : FinitePlace K, v ∈ sx ↔ v x ≠ 1 := fun v =>
    (FinitePlace.hasFiniteMulSupport hx).mem_toFinset
  have hmemy : ∀ v : FinitePlace K, v ∈ sy ↔ v y ≠ 1 := fun v =>
    (FinitePlace.hasFiniteMulSupport hy).mem_toFinset
  have hsupp_xy : Function.support
      (fun v : FinitePlace K => max (Real.log (v (x * y))) 0) ⊆ s := by
    intro v hv
    change v ∈ sx ∪ sy
    rw [Finset.mem_union]
    by_contra hcon
    simp only [not_or] at hcon
    have hx1 : v x = 1 := by
      by_contra h1
      exact hcon.1 ((hmemx v).mpr h1)
    have hy1 : v y = 1 := by
      by_contra h1
      exact hcon.2 ((hmemy v).mpr h1)
    refine hv ?_
    change max (Real.log (v (x * y))) 0 = 0
    rw [hpoint_fin v, hx1, hy1, Real.log_one, add_zero, max_self]
  have hsupp_x : Function.support
      (fun v : FinitePlace K => max (Real.log (v x)) 0) ⊆ s := by
    intro v hv
    change v ∈ sx ∪ sy
    rw [Finset.mem_union]
    refine Or.inl ?_
    rw [hmemx v]
    intro h1
    exact hv (by
      change max (Real.log (v x)) 0 = 0
      rw [h1, Real.log_one, max_self])
  have hsupp_y : Function.support
      (fun v : FinitePlace K => max (Real.log (v y)) 0) ⊆ s := by
    intro v hv
    change v ∈ sx ∪ sy
    rw [Finset.mem_union]
    refine Or.inr ?_
    rw [hmemy v]
    intro h1
    exact hv (by
      change max (Real.log (v y)) 0 = 0
      rw [h1, Real.log_one, max_self])
  have hfin : (∑ᶠ v : FinitePlace K, max (Real.log (v (x * y))) 0) ≤
      ∑ᶠ v : FinitePlace K, max (Real.log (v x)) 0 +
        ∑ᶠ v : FinitePlace K, max (Real.log (v y)) 0 := by
    rw [finsum_eq_sum_of_support_subset
        (fun v : FinitePlace K => max (Real.log (v (x * y))) 0) hsupp_xy,
      finsum_eq_sum_of_support_subset
        (fun v : FinitePlace K => max (Real.log (v x)) 0) hsupp_x,
      finsum_eq_sum_of_support_subset
        (fun v : FinitePlace K => max (Real.log (v y)) 0) hsupp_y,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [hpoint_fin v]
    exact max_add_zero_le _ _
  unfold height
  linarith

/-! ### 高度的加法不等式与费马高度界

有限位点用非阿基米德三角不等式 `v(x+y) ≤ max (v x) (v y)`，不付常数；
无穷位点用 `w(x+y) ≤ w x + w y`，每处付 `log 2`，合计 `[K:ℚ] · log 2`。
由此得到费马三元组的高度记账：

`n h(z) ≤ n h(x) + n h(y) + [K:ℚ] log 2`。 -/

/-- `max (log (max a b)) 0 ≤ max (log a) 0 + max (log b) 0`（`a, b ≥ 0`）。 -/
theorem log_pos_max_le {a b : ℝ} (ha : 0 ≤ a) (_hb : 0 ≤ b) :
    max (Real.log (max a b)) 0 ≤ max (Real.log a) 0 + max (Real.log b) 0 := by
  have h0 : 0 ≤ max a b := le_trans ha (le_max_left a b)
  rcases le_total (max a b) 1 with h | h
  · rw [max_eq_right (Real.log_nonpos h0 h)]
    exact add_nonneg (le_max_right _ _) (le_max_right _ _)
  · rcases eq_or_lt_of_le h with h1 | h1
    · have hlog : Real.log (max a b) = 0 := by
        rw [← h1, Real.log_one]
      rw [hlog, max_self]
      exact add_nonneg (le_max_right _ _) (le_max_right _ _)
    · have hlog0 : 0 < Real.log (max a b) := Real.log_pos h1
      rw [max_eq_left (le_of_lt hlog0)]
      rcases le_total a b with hab | hab
      · rw [max_eq_right hab]
        calc Real.log b ≤ max (Real.log b) 0 := le_max_left _ _
          _ ≤ max (Real.log a) 0 + max (Real.log b) 0 :=
              le_add_of_nonneg_left (le_max_right _ _)
      · rw [max_eq_left hab]
        calc Real.log a ≤ max (Real.log a) 0 := le_max_left _ _
          _ ≤ max (Real.log a) 0 + max (Real.log b) 0 :=
              le_add_of_nonneg_right (le_max_right _ _)

/-- `max (log (a + b)) 0 ≤ max (log a) 0 + max (log b) 0 + log 2`（`a, b ≥ 0`）。 -/
theorem log_pos_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    max (Real.log (a + b)) 0 ≤ max (Real.log a) 0 + max (Real.log b) 0 + Real.log 2 := by
  have h0 : 0 ≤ a + b := add_nonneg ha hb
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rcases le_total (a + b) 1 with h | h
  · rw [max_eq_right (Real.log_nonpos h0 h)]
    linarith [le_max_right (Real.log a) 0, le_max_right (Real.log b) 0]
  · rcases eq_or_lt_of_le h with h1 | h1
    · have hlog : Real.log (a + b) = 0 := by
        rw [← h1, Real.log_one]
      rw [hlog, max_self]
      linarith [le_max_right (Real.log a) 0, le_max_right (Real.log b) 0]
    · have hpos : 0 < a + b := lt_trans zero_lt_one h1
      have hlog0 : 0 < Real.log (a + b) := Real.log_pos h1
      rw [max_eq_left (le_of_lt hlog0)]
      have hMle : a + b ≤ 2 * max a b := by
        linarith [le_max_left a b, le_max_right a b]
      have hMpos : 0 < max a b := by linarith
      have hstep : Real.log (a + b) ≤ Real.log (2 * max a b) := Real.log_le_log hpos hMle
      have hlog2M : Real.log (2 * max a b) = Real.log 2 + Real.log (max a b) := by
        rw [Real.log_mul (by norm_num) (ne_of_gt hMpos)]
      have hmax := log_pos_max_le ha hb
      have hlogM : Real.log (max a b) ≤ max (Real.log a) 0 + max (Real.log b) 0 := by
        rcases le_total (max a b) 1 with hM1 | hM1
        · have hle0 : Real.log (max a b) ≤ 0 := Real.log_nonpos (le_of_lt hMpos) hM1
          linarith [le_max_right (Real.log a) 0, le_max_right (Real.log b) 0]
        · rcases eq_or_lt_of_le hM1 with hM1' | hM1'
          · rw [← hM1', Real.log_one]
            linarith [le_max_right (Real.log a) 0, le_max_right (Real.log b) 0]
          · simpa [max_eq_left (le_of_lt (Real.log_pos hM1'))] using hmax
      linarith

/-- 若 `c ≤ max a b`，则 `log⁺ c ≤ log⁺ a + log⁺ b`（`a, b, c ≥ 0`）。 -/
theorem log_pos_le_max {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : c ≤ max a b) :
    max (Real.log c) 0 ≤ max (Real.log a) 0 + max (Real.log b) 0 := by
  rcases eq_or_lt_of_le hc with hc0 | hcpos
  · rw [← hc0, Real.log_zero, max_self]
    exact add_nonneg (le_max_right _ _) (le_max_right _ _)
  · refine le_trans ?_ (log_pos_max_le ha hb)
    refine max_le ?_ ?_
    · exact le_trans (Real.log_le_log hcpos h) (le_max_left _ _)
    · exact le_max_right _ _

/-- 若 `c ≤ a + b`，则 `log⁺ c ≤ log⁺ a + log⁺ b + log 2`（`a, b, c ≥ 0`）。 -/
theorem log_pos_le_add {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : c ≤ a + b) :
    max (Real.log c) 0 ≤ max (Real.log a) 0 + max (Real.log b) 0 + Real.log 2 := by
  rcases eq_or_lt_of_le hc with hc0 | hcpos
  · rw [← hc0, Real.log_zero, max_self]
    have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    linarith [le_max_right (Real.log a) 0, le_max_right (Real.log b) 0]
  · refine le_trans ?_ (log_pos_add_le ha hb)
    refine max_le ?_ ?_
    · exact le_trans (Real.log_le_log hcpos h) (le_max_left _ _)
    · exact le_max_right _ _

/-- **高度的加法不等式**：`h(x + y) ≤ h(x) + h(y) + [K:ℚ] log 2`。 -/
theorem height_add_le {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    height (x + y) ≤ height x + height y + (Module.finrank ℚ K : ℝ) * Real.log 2 := by
  classical
  have hinf : (∑ w : InfinitePlace K, (w.mult : ℝ) * max (Real.log (w (x + y))) 0) ≤
      ∑ w : InfinitePlace K, (w.mult : ℝ) * max (Real.log (w x)) 0 +
        ∑ w : InfinitePlace K, (w.mult : ℝ) * max (Real.log (w y)) 0 +
          (Module.finrank ℚ K : ℝ) * Real.log 2 := by
    have hpoint : ∀ w : InfinitePlace K,
        (w.mult : ℝ) * max (Real.log (w (x + y))) 0 ≤
          (w.mult : ℝ) * max (Real.log (w x)) 0 +
            (w.mult : ℝ) * max (Real.log (w y)) 0 + (w.mult : ℝ) * Real.log 2 := by
      intro w
      have hwx : (0 : ℝ) ≤ w x := w.1.nonneg x
      have hwy : (0 : ℝ) ≤ w y := w.1.nonneg y
      have hwxy : (0 : ℝ) ≤ w (x + y) := w.1.nonneg (x + y)
      have h1 : max (Real.log (w (x + y))) 0 ≤
          max (Real.log (w x)) 0 + max (Real.log (w y)) 0 + Real.log 2 :=
        log_pos_le_add hwx hwy hwxy (w.1.add_le' x y)
      calc (w.mult : ℝ) * max (Real.log (w (x + y))) 0
          ≤ (w.mult : ℝ) * (max (Real.log (w x)) 0 + max (Real.log (w y)) 0 +
              Real.log 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (w.mult : ℝ) * max (Real.log (w x)) 0 +
              (w.mult : ℝ) * max (Real.log (w y)) 0 + (w.mult : ℝ) * Real.log 2 := by
            ring
    calc (∑ w : InfinitePlace K, (w.mult : ℝ) * max (Real.log (w (x + y))) 0)
        ≤ ∑ w : InfinitePlace K, ((w.mult : ℝ) * max (Real.log (w x)) 0 +
            (w.mult : ℝ) * max (Real.log (w y)) 0 + (w.mult : ℝ) * Real.log 2) :=
          Finset.sum_le_sum fun w _ => hpoint w
      _ = ∑ w : InfinitePlace K, (w.mult : ℝ) * max (Real.log (w x)) 0 +
            ∑ w : InfinitePlace K, (w.mult : ℝ) * max (Real.log (w y)) 0 +
              (Module.finrank ℚ K : ℝ) * Real.log 2 := by
          have hmult : ∑ w : InfinitePlace K, (w.mult : ℝ) = (Module.finrank ℚ K : ℝ) := by
            rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hmult]
  let sx : Finset (FinitePlace K) := (FinitePlace.hasFiniteMulSupport hx).toFinset
  let sy : Finset (FinitePlace K) := (FinitePlace.hasFiniteMulSupport hy).toFinset
  let s : Finset (FinitePlace K) := sx ∪ sy
  have hmemx : ∀ v : FinitePlace K, v ∈ sx ↔ v x ≠ 1 := fun v =>
    (FinitePlace.hasFiniteMulSupport hx).mem_toFinset
  have hmemy : ∀ v : FinitePlace K, v ∈ sy ↔ v y ≠ 1 := fun v =>
    (FinitePlace.hasFiniteMulSupport hy).mem_toFinset
  have hsupp_xy : Function.support
      (fun v : FinitePlace K => max (Real.log (v (x + y))) 0) ⊆ s := by
    intro v hv
    change v ∈ sx ∪ sy
    rw [Finset.mem_union]
    by_contra hcon
    simp only [not_or] at hcon
    have hx1 : v x = 1 := by
      by_contra h1
      exact hcon.1 ((hmemx v).mpr h1)
    have hy1 : v y = 1 := by
      by_contra h1
      exact hcon.2 ((hmemy v).mpr h1)
    have hle : v (x + y) ≤ 1 := by
      calc v (x + y) ≤ max (v x) (v y) := FinitePlace.add_le v x y
        _ = max 1 1 := by rw [hx1, hy1]
        _ = 1 := max_self 1
    have hlog : Real.log (v (x + y)) ≤ 0 := Real.log_nonpos (v.1.nonneg (x + y)) hle
    refine hv ?_
    change max (Real.log (v (x + y))) 0 = 0
    rw [max_eq_right hlog]
  have hsupp_x : Function.support
      (fun v : FinitePlace K => max (Real.log (v x)) 0) ⊆ s := by
    intro v hv
    change v ∈ sx ∪ sy
    rw [Finset.mem_union]
    refine Or.inl ?_
    rw [hmemx v]
    intro h1
    refine hv ?_
    change max (Real.log (v x)) 0 = 0
    rw [h1, Real.log_one, max_self]
  have hsupp_y : Function.support
      (fun v : FinitePlace K => max (Real.log (v y)) 0) ⊆ s := by
    intro v hv
    change v ∈ sx ∪ sy
    rw [Finset.mem_union]
    refine Or.inr ?_
    rw [hmemy v]
    intro h1
    refine hv ?_
    change max (Real.log (v y)) 0 = 0
    rw [h1, Real.log_one, max_self]
  have hfin : (∑ᶠ v : FinitePlace K, max (Real.log (v (x + y))) 0) ≤
      ∑ᶠ v : FinitePlace K, max (Real.log (v x)) 0 +
        ∑ᶠ v : FinitePlace K, max (Real.log (v y)) 0 := by
    rw [finsum_eq_sum_of_support_subset
        (fun v : FinitePlace K => max (Real.log (v (x + y))) 0) hsupp_xy,
      finsum_eq_sum_of_support_subset
        (fun v : FinitePlace K => max (Real.log (v x)) 0) hsupp_x,
      finsum_eq_sum_of_support_subset
        (fun v : FinitePlace K => max (Real.log (v y)) 0) hsupp_y,
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v _ =>
      log_pos_le_max (v.1.nonneg x) (v.1.nonneg y) (v.1.nonneg (x + y))
        (FinitePlace.add_le v x y)
  unfold height
  linarith

/-- **高度的次加性（商）**：`h(x / y) ≤ h(x) + h(y)`。 -/
theorem height_div_le {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    height (x / y) ≤ height x + height y := by
  have hy' : y⁻¹ ≠ 0 := inv_ne_zero hy
  rw [div_eq_mul_inv]
  calc height (x * y⁻¹) ≤ height x + height y⁻¹ := height_mul_le hx hy'
    _ = height x + height y := by rw [height_inv hy]

/-- 高度非负。 -/
theorem height_nonneg (x : K) : 0 ≤ height x := by
  classical
  rcases eq_or_ne x 0 with rfl | hx
  · simp [height]
  · have h := two_mul_height_eq hx
    have hinf : 0 ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * |Real.log (w x)| :=
      Finset.sum_nonneg fun w _ => mul_nonneg (by positivity) (abs_nonneg _)
    have hfin : 0 ≤ ∑ᶠ v : FinitePlace K, |Real.log (v x)| := by
      let s : Finset (FinitePlace K) := (FinitePlace.hasFiniteMulSupport hx).toFinset
      have hmem : ∀ v : FinitePlace K, v ∈ s ↔ v x ≠ 1 := fun v =>
        (FinitePlace.hasFiniteMulSupport hx).mem_toFinset
      have hsupp : Function.support (fun v : FinitePlace K => |Real.log (v x)|) ⊆ s := by
        intro v hv
        rw [Finset.mem_coe, hmem]
        intro h1
        refine hv ?_
        change |Real.log (v x)| = 0
        rw [h1, Real.log_one, abs_zero]
      rw [finsum_eq_sum_of_support_subset (fun v : FinitePlace K => |Real.log (v x)|) hsupp]
      exact Finset.sum_nonneg fun v _ => abs_nonneg _
    linarith

/-- **费马三元组的高度记账**：`x^n + y^n = z^n` 时

`n h(z) ≤ n h(x) + n h(y) + [K:ℚ] log 2`。 -/
theorem fermat_height_bound {x y z : K} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    {n : ℕ} (hF : x ^ n + y ^ n = z ^ n) :
    (n : ℝ) * height z ≤ (n : ℝ) * height x + (n : ℝ) * height y +
      (Module.finrank ℚ K : ℝ) * Real.log 2 := by
  have h1 : height (z ^ n) = (n : ℝ) * height z := height_pow hz n
  have h2 : height (x ^ n + y ^ n) ≤
      height (x ^ n) + height (y ^ n) + (Module.finrank ℚ K : ℝ) * Real.log 2 :=
    height_add_le (pow_ne_zero n hx) (pow_ne_zero n hy)
  have h3 : height (x ^ n) = (n : ℝ) * height x := height_pow hx n
  have h4 : height (y ^ n) = (n : ℝ) * height y := height_pow hy n
  calc (n : ℝ) * height z = height (z ^ n) := h1.symm
    _ = height (x ^ n + y ^ n) := by rw [hF]
    _ ≤ height (x ^ n) + height (y ^ n) + (Module.finrank ℚ K : ℝ) * Real.log 2 := h2
    _ = (n : ℝ) * height x + (n : ℝ) * height y +
          (Module.finrank ℚ K : ℝ) * Real.log 2 := by rw [h3, h4]

/-- 实嵌入处的熵缺陷仍严格为正：费马关系逐个实嵌入下降为实数关系。 -/
theorem realEmbedding_log_defect_pos {σ : K →+* ℝ} {x y z : K} {n : ℕ}
    (hx : 0 < σ x) (hy : 0 < σ y) (hz : 0 < σ z) (hn : 0 < n)
    (hF : x ^ n + y ^ n = z ^ n) :
    0 < σ z ^ n * Real.log (σ z) - σ x ^ n * Real.log (σ x) - σ y ^ n * Real.log (σ y) := by
  have hF' : σ x ^ n + σ y ^ n = σ z ^ n := by
    rw [← map_pow, ← map_pow, ← map_pow, ← map_add, hF]
  exact fermat_log_defect_pos hx hy hz hn hF'

end Height

end FormalDerivative
