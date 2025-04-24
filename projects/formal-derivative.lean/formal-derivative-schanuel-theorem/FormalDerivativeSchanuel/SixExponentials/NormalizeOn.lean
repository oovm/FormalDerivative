import FormalDerivativeSchanuel.SixExponentials.ExpSum

/-!
# 六指数定理：有限集上的归一化指数和

第五个逻辑块的前置：把归一化从 `univ` 推广到任意有限频率集 `s`。
这使零点计数归纳可以在 `s.erase a` 上递归。
-/

namespace FormalDerivativeSchanuel
namespace SixExponentials

/-- 有限集上的实指数和。 -/
noncomputable def expSumOn {ι : Type*} (s : Finset ι) (μ c : ι → ℝ) : ℝ → ℝ :=
  fun t => ∑ i ∈ s, c i * Real.exp (μ i * t)

/-- 有限集指数和的导数。 -/
theorem hasDerivAt_expSumOn {ι : Type*} (s : Finset ι) (μ c : ι → ℝ) (t : ℝ) :
    HasDerivAt (expSumOn s μ c)
      (∑ i ∈ s, c i * (μ i * Real.exp (μ i * t))) t := by
  have h : ∀ i ∈ s,
      HasDerivAt (fun s : ℝ => c i * Real.exp (μ i * s))
        (c i * (μ i * Real.exp (μ i * t))) t :=
    fun i _ => hasDerivAt_exp_mul (μ i) (c i) t
  have hsum := HasDerivAt.sum h
  convert hsum using 1
  ext u
  simp [expSumOn]

/-- 有限集指数和连续。 -/
theorem continuous_expSumOn {ι : Type*} (s : Finset ι) (μ c : ι → ℝ) :
    Continuous (expSumOn s μ c) := by
  unfold expSumOn
  exact continuous_finsetSum _ fun i _ =>
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))

/-- 有限集 `s` 上的归一化指数和。 -/
noncomputable def normalizeExpSumOn {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (μ c : ι → ℝ) (i0 : ι) : ℝ → ℝ :=
  fun t => Real.exp (-(μ i0 * t)) * expSumOn s μ c t

/-- 归一化后的显式形式。 -/
theorem normalizeExpSumOn_eq {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (μ c : ι → ℝ) (i0 : ι) (hs : i0 ∈ s) (t : ℝ) :
    normalizeExpSumOn s μ c i0 t =
      c i0 + ∑ i ∈ s.erase i0, c i * Real.exp ((μ i - μ i0) * t) := by
  unfold normalizeExpSumOn expSumOn
  rw [Finset.mul_sum]
  rw [← Finset.add_sum_erase s
    (fun i => Real.exp (-(μ i0 * t)) * (c i * Real.exp (μ i * t))) hs]
  have hterm : Real.exp (-(μ i0 * t)) * (c i0 * Real.exp (μ i0 * t)) = c i0 := by
    calc
      Real.exp (-(μ i0 * t)) * (c i0 * Real.exp (μ i0 * t))
          = c i0 * (Real.exp (-(μ i0 * t)) * Real.exp (μ i0 * t)) := by ring
      _ = c i0 := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hsum : (∑ i ∈ s.erase i0,
      Real.exp (-(μ i0 * t)) * (c i * Real.exp (μ i * t))) =
      ∑ i ∈ s.erase i0, c i * Real.exp ((μ i - μ i0) * t) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    calc
      Real.exp (-(μ i0 * t)) * (c i * Real.exp (μ i * t))
          = c i * (Real.exp (-(μ i0 * t)) * Real.exp (μ i * t)) := by ring
      _ = c i * Real.exp ((μ i - μ i0) * t) := by
            rw [← Real.exp_add]
            congr 1
            ring
  rw [hterm, hsum]

/-- 归一化不改变零点（相对于原有限和）。 -/
theorem normalizeExpSumOn_eq_zero_iff {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (μ c : ι → ℝ) (i0 : ι) (t : ℝ) :
    normalizeExpSumOn s μ c i0 t = 0 ↔ expSumOn s μ c t = 0 := by
  unfold normalizeExpSumOn
  rw [mul_eq_zero]
  constructor
  · rintro (h | h)
    · exact absurd h (Real.exp_ne_zero _)
    · exact h
  · intro h
    exact Or.inr h

/-- 归一化后的导数：频率减少一项。 -/
theorem hasDerivAt_normalizeExpSumOn {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (μ c : ι → ℝ) (i0 : ι) (hs : i0 ∈ s) (t : ℝ) :
    HasDerivAt (normalizeExpSumOn s μ c i0)
      (∑ i ∈ s.erase i0,
        c i * ((μ i - μ i0) * Real.exp ((μ i - μ i0) * t))) t := by
  rw [show normalizeExpSumOn s μ c i0 = fun t =>
      c i0 + ∑ i ∈ s.erase i0, c i * Real.exp ((μ i - μ i0) * t) from by
    funext s'
    exact normalizeExpSumOn_eq s μ c i0 hs s']
  have h : ∀ i ∈ s.erase i0,
      HasDerivAt (fun t : ℝ => c i * Real.exp ((μ i - μ i0) * t))
        (c i * ((μ i - μ i0) * Real.exp ((μ i - μ i0) * t))) t :=
    fun i _ => hasDerivAt_exp_mul (μ i - μ i0) (c i) t
  have hsum := HasDerivAt.sum h
  have hconst : HasDerivAt (fun _ : ℝ => c i0) 0 t := hasDerivAt_const t (c i0)
  convert hconst.add hsum using 1
  · ext u
    simp
  · simp

/-- 归一化指数和连续。 -/
theorem continuous_normalizeExpSumOn {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (μ c : ι → ℝ) (i0 : ι) :
    Continuous (normalizeExpSumOn s μ c i0) := by
  unfold normalizeExpSumOn
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul
    (continuous_expSumOn s μ c)

end SixExponentials
end FormalDerivativeSchanuel
