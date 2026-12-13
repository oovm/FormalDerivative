import FormalDerivativeRiemann.DedekindPeriod
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! A nonzero zeroth trace coefficient supplies one summable translate at half
scale. A Gaussian weight then gives a single summable majorant for all translates. -/

namespace FormalDerivativeRiemann.Dedekind

open NumberField NumberField.mixedEmbedding FormalDerivativeElementary MeasureTheory Finset
open scoped Classical nonZeroDivisors Real
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {K : Type*} [Field K] [NumberField K]
variable (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)

private theorem gaussian_ne (a : InfinitePlace K → ℝ) (x : mixedSpace K) :
    mixedGaussian a x ≠ 0 := by
  unfold mixedGaussian realGaussian complexGaussian
  exact mul_ne_zero (prod_ne_zero_iff.mpr fun _ _ => Complex.exp_ne_zero _)
    (prod_ne_zero_iff.mpr fun _ _ => Complex.exp_ne_zero _)

private theorem gaussian_cont (a : InfinitePlace K → ℝ) : Continuous (mixedGaussian a) := by
  unfold mixedGaussian realGaussian complexGaussian
  fun_prop

private theorem real_bound (a x y : ℝ) :
    ‖realGaussian a x‖ * ‖realGaussian a y‖ ≤ ‖realGaussian (a / 2) (x + y)‖ := by
  simp only [realGaussian, Complex.norm_exp, ← Complex.ofReal_neg, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re, ← Real.exp_add, Real.exp_le_exp]
  have h : (x + y) ^ 2 ≤ 4 * (x ^ 2 + y ^ 2) := by nlinarith [sq_nonneg (x - y)]
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ π * a ^ 2 by positivity)]

private theorem complex_bound (a : ℝ) (x y : ℂ) :
    ‖complexGaussian a x‖ * ‖complexGaussian a y‖ ≤ ‖complexGaussian (a / 2) (x + y)‖ := by
  have hn (b : ℝ) (z : ℂ) : ‖complexGaussian b z‖ = Real.exp (-(2 * π * b ^ 2) * ‖z‖ ^ 2) := by
    rw [complexGaussian, Complex.norm_exp]
    congr 1
    convert Complex.ofReal_re (-(2 * π * b ^ 2) * ‖z‖ ^ 2) using 2
    push_cast
    rfl
  rw [hn, hn, hn, ← Real.exp_add, Real.exp_le_exp]
  have h : ‖x + y‖ ^ 2 ≤ 4 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    have he := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
    nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ π * a ^ 2 by positivity)]

private theorem gaussian_bound (a : InfinitePlace K → ℝ) (x y : mixedSpace K) :
    ‖mixedGaussian a x‖ * ‖mixedGaussian a y‖ ≤
      ‖mixedGaussian (fun w => a w / 2) (x + y)‖ := by
  simp only [mixedGaussian, norm_mul, norm_prod, Prod.fst_add, Prod.snd_add, Pi.add_apply]
  rw [mul_mul_mul_comm, ← prod_mul_distrib, ← prod_mul_distrib]
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · exact prod_le_prod₀ (fun _ _ => by positivity) (fun _ _ => real_bound _ _ _)
  · exact prod_le_prod₀ (fun _ _ => by positivity) (fun _ _ => complex_bound _ _ _)

/-- If every translate were nonsummable, the period would be identically zero,
contradicting its nonzero integral over the actual lattice cell. -/
theorem idealPeriod_anchor (a : InfinitePlace K → ℝ) (ha : ∀ w, 0 < a w) :
    ∃ z : mixedSpace K, Summable (fun u : idealLattice K I => ‖mixedGaussian a (u.val + z)‖) := by
  by_contra! hn
  have he (x : mixedSpace K) : idealPeriod I a x = 0 :=
    tsum_eq_zero_of_not_summable (fun h => hn x h.norm)
  have hc := idealPeriod_basis_coefficient I a ha 0
  simp only [he, mul_zero, integral_zero, zero_div] at hc
  exact (mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr (thetaScale_pos I a ha).ne'))
    (gaussian_ne _ _)) hc.symm

private theorem weighted_bound (a : InfinitePlace K → ℝ) (z x u : mixedSpace K) :
    ‖mixedGaussian a (u + x) * mixedGaussian a (z - x)‖ ≤
      ‖mixedGaussian (fun w => a w / 2) (u + z)‖ := by
  rw [norm_mul]
  simpa only [add_assoc, add_sub_cancel] using gaussian_bound a (u + x) (z - x)

/-- Absolute convergence also holds on the zero coset, not just almost everywhere. -/
theorem idealPeriod_summable (a : InfinitePlace K → ℝ) (ha : ∀ w, 0 < a w)
    (x : mixedSpace K) : Summable (fun u : idealLattice K I => ‖mixedGaussian a (u.val + x)‖) := by
  obtain ⟨z, hz⟩ := idealPeriod_anchor I (fun w => a w / 2) (fun w => half_pos (ha w))
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    (hz.div_const ‖mixedGaussian a (z - x)‖)
  intro u
  apply (le_div_iff₀ (norm_pos_iff.mpr (gaussian_ne a (z - x)))).mpr
  rw [← norm_mul]
  exact weighted_bound a z x u.val

theorem idealPeriod_continuous (a : InfinitePlace K → ℝ) (ha : ∀ w, 0 < a w) :
    Continuous (idealPeriod I a) := by
  obtain ⟨z, hz⟩ := idealPeriod_anchor I (fun w => a w / 2) (fun w => half_pos (ha w))
  have hw : Continuous (fun x => ∑' u : idealLattice K I,
      mixedGaussian a (u.val + x) * mixedGaussian a (z - x)) :=
    continuous_tsum (fun u => ((gaussian_cont a).comp (continuous_const.add continuous_id)).mul
      ((gaussian_cont a).comp (continuous_const.sub continuous_id))) hz
      (fun u x => weighted_bound a z x u.val)
  have hd := hw.div ((gaussian_cont a).comp (continuous_const.sub continuous_id))
    (fun x => gaussian_ne a (z - x))
  convert hd using 1
  ext1 x
  simp only [Pi.div_apply, Function.comp_apply, Pi.sub_apply, id_eq, tsum_mul_right, idealPeriod,
    mul_div_cancel_right₀ _ (gaussian_ne a (z - x))]

end FormalDerivativeRiemann.Dedekind
