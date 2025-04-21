import FormalDerivativeSchanuel.SixExponentials.ExpSum

/-!
# 六指数定理：指数和的归一化

第三个逻辑块：除以一个指数因子，把 \(N\) 项指数和化为一个常数项加
\(N-1\) 项指数和：

\[
e^{-\mu_{i_0}t}\sum_i c_i e^{\mu_it}
=c_{i_0}+\sum_{i\ne i_0}c_i e^{(\mu_i-\mu_{i_0})t}.
\]

零点不变，频率减少一项。这是零点计数归纳的代数入口。
-/

namespace FormalDerivativeSchanuel
namespace SixExponentials

open Finset

/-- 除以 \(e^{\mu_{i_0}t}\) 后的归一化指数和。 -/
noncomputable def normalizeExpSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ c : ι → ℝ) (i0 : ι) : ℝ → ℝ :=
  fun t => Real.exp (-(μ i0 * t)) * expSum μ c t

/-- 归一化后的显式形式。 -/
theorem normalizeExpSum_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ c : ι → ℝ) (i0 : ι) (t : ℝ) :
    normalizeExpSum μ c i0 t =
      c i0 + ∑ i ∈ Finset.univ.erase i0, c i * Real.exp ((μ i - μ i0) * t) := by
  unfold normalizeExpSum expSum
  rw [Finset.mul_sum]
  rw [← Finset.add_sum_erase (Finset.univ : Finset ι)
    (fun i => Real.exp (-(μ i0 * t)) * (c i * Real.exp (μ i * t)))
    (Finset.mem_univ i0)]
  have hterm : Real.exp (-(μ i0 * t)) * (c i0 * Real.exp (μ i0 * t)) = c i0 := by
    calc
      Real.exp (-(μ i0 * t)) * (c i0 * Real.exp (μ i0 * t))
          = c i0 * (Real.exp (-(μ i0 * t)) * Real.exp (μ i0 * t)) := by ring
      _ = c i0 := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hsum : (∑ i ∈ Finset.univ.erase i0,
      Real.exp (-(μ i0 * t)) * (c i * Real.exp (μ i * t))) =
      ∑ i ∈ Finset.univ.erase i0, c i * Real.exp ((μ i - μ i0) * t) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    calc
      Real.exp (-(μ i0 * t)) * (c i * Real.exp (μ i * t))
          = c i * (Real.exp (-(μ i0 * t)) * Real.exp (μ i * t)) := by ring
      _ = c i * Real.exp ((μ i - μ i0) * t) := by
            rw [← Real.exp_add]
            congr 1
            ring
  rw [hterm, hsum]

/-- 归一化不改变零点。 -/
theorem normalizeExpSum_eq_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ c : ι → ℝ) (i0 : ι) (t : ℝ) :
    normalizeExpSum μ c i0 t = 0 ↔ expSum μ c t = 0 := by
  unfold normalizeExpSum
  rw [mul_eq_zero]
  constructor
  · rintro (h | h)
    · exact absurd h (Real.exp_ne_zero _)
    · exact h
  · intro h
    exact Or.inr h

/-- 归一化后的导数：频率减少一项。 -/
theorem hasDerivAt_normalizeExpSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ c : ι → ℝ) (i0 : ι) (t : ℝ) :
    HasDerivAt (normalizeExpSum μ c i0)
      (∑ i ∈ Finset.univ.erase i0,
        c i * ((μ i - μ i0) * Real.exp ((μ i - μ i0) * t))) t := by
  rw [show normalizeExpSum μ c i0 = fun s =>
      c i0 + ∑ i ∈ Finset.univ.erase i0, c i * Real.exp ((μ i - μ i0) * s) from by
    funext s
    exact normalizeExpSum_eq μ c i0 s]
  have h : ∀ i ∈ Finset.univ.erase i0,
      HasDerivAt (fun s : ℝ => c i * Real.exp ((μ i - μ i0) * s))
        (c i * ((μ i - μ i0) * Real.exp ((μ i - μ i0) * t))) t :=
    fun i _ => hasDerivAt_exp_mul (μ i - μ i0) (c i) t
  have hsum := HasDerivAt.sum h
  have hconst : HasDerivAt (fun _ : ℝ => c i0) 0 t := hasDerivAt_const t (c i0)
  convert hconst.add hsum using 1
  · ext s
    simp
  · simp

end SixExponentials
end FormalDerivativeSchanuel
