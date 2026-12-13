import FormalDerivativeRiemann.DedekindFibrePeriod

/-! On a compact log window each scale has a positive minimum. The resulting
single anisotropic majorant also works for every subseries of lattice points. -/

namespace FormalDerivativeRiemann.Dedekind

open NumberField NumberField.mixedEmbedding FormalDerivativeElementary
open scoped Classical nonZeroDivisors Real ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {K : Type*} [Field K] [NumberField K]
variable (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
open NumberField.Units.dirichletUnitTheorem Finset

private theorem real_decreasing {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (y : ℝ) :
    ‖realGaussian b y‖ ≤ ‖realGaussian a y‖ := by
  simp only [realGaussian, Complex.norm_exp, ← Complex.ofReal_neg, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re, Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ ha.le hab 2) (neg_nonpos.mpr Real.pi_pos.le))
    (sq_nonneg _)

private theorem complex_decreasing {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (y : ℂ) :
    ‖complexGaussian b y‖ ≤ ‖complexGaussian a y‖ := by
  have hn (c : ℝ) : ‖complexGaussian c y‖ = Real.exp (-(2 * π * c ^ 2) * ‖y‖ ^ 2) := by
    rw [complexGaussian, Complex.norm_exp]
    congr 1
    convert Complex.ofReal_re (-(2 * π * c ^ 2) * ‖y‖ ^ 2) using 2
    push_cast
    rfl
  rw [hn, hn, Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_right (neg_le_neg (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ha.le hab 2) (by positivity))) (sq_nonneg _)

theorem mixedGaussian_scale_bound {a b : InfinitePlace K → ℝ} (ha : ∀ w, 0 < a w)
    (hab : ∀ w, a w ≤ b w) (y : mixedSpace K) :
    ‖mixedGaussian b y‖ ≤ ‖mixedGaussian a y‖ := by
  simp only [mixedGaussian, norm_mul, norm_prod]
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · exact prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun w _ => real_decreasing (ha w.val) (hab w.val) _)
  · exact prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun w _ => complex_decreasing (ha w.val) (hab w.val) _)

theorem fibreScale_continuous (t : ℝ) (w : InfinitePlace K) :
    Continuous (fun x => fibreScale I t x w) := by
  by_cases h : w = w₀
  · simp only [fibreScale, logFibre, dite_eq_left h]
    fun_prop
  · simp only [fibreScale, logFibre, dite_eq_right h]
    fun_prop

theorem fibreTheta_majorant (t : ℝ) {s : Set (logSpace K)} (hs : IsCompact s)
    (hne : s.Nonempty) :
    ∃ g : {u : idealLattice K I // u ≠ 0} → ℝ, Summable g ∧
      ∀ u x, x ∈ s → ‖mixedGaussian (fibreScale I t x) u.val.val‖ ≤ g u := by
  choose z _ hz using fun w => hs.exists_isMinOn hne (fibreScale_continuous I t w).continuousOn
  let a := fun w => fibreScale I t (z w) w
  have ha : ∀ w, 0 < a w := fun w => fibreScale_pos I t (z w) w
  refine ⟨_, puncturedTheta_summable I a ha, fun u x hx => ?_⟩
  exact mixedGaussian_scale_bound ha (fun w => hz w hx) _

private theorem gaussian_scale_cont (y : mixedSpace K) :
    Continuous (fun a : InfinitePlace K → ℝ => mixedGaussian a y) := by
  have hr (z : ℝ) : Continuous (fun r : ℝ => realGaussian r z) := by
    exact Complex.continuous_exp.comp
      ((continuous_const.mul (Complex.continuous_ofReal.pow 2)).mul continuous_const)
  have hc (z : ℂ) : Continuous (fun r : ℝ => complexGaussian r z) := by
    exact Complex.continuous_exp.comp
      ((continuous_const.mul (Complex.continuous_ofReal.pow 2)).neg.mul continuous_const)
  unfold mixedGaussian
  apply Continuous.mul
  · exact continuous_finsetProd _ (fun w _ => (hr (y.1 w)).comp (continuous_apply w.val))
  · exact continuous_finsetProd _ (fun w _ => (hc (y.2 w)).comp (continuous_apply w.val))

theorem fibreTheta_continuous (t : ℝ) : Continuous (fibreTheta I t) := by
  have ha : Continuous (fibreScale I t) := continuous_pi (fibreScale_continuous I t)
  have hc (y : mixedSpace K) : Continuous (fun x => mixedGaussian (fibreScale I t x) y) :=
    (gaussian_scale_cont y).comp ha
  apply continuous_iff_continuousAt.mpr
  intro x
  have hs := isCompact_closedBall x 1
  obtain ⟨g, hg, hb⟩ := fibreTheta_majorant I t hs
    ⟨x, Metric.mem_closedBall_self zero_le_one⟩
  have hon : ContinuousOn (fibreTheta I t) (Metric.closedBall x 1) :=
    continuousOn_tsum (f := fun (u : {u : idealLattice K I // u ≠ 0}) x =>
      mixedGaussian (fibreScale I t x) u.val.val) (fun u => (hc u.val.val).continuousOn) hg hb
  exact hon.continuousAt (Metric.closedBall_mem_nhds x zero_lt_one)

end FormalDerivativeRiemann.Dedekind
