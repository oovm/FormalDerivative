import FormalDerivativeRiemann.DedekindFactorialCriterion

/-!
# 保留柯西估计的另一侧：任意数域素数窗口的超额
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem momentExcess_of_regular_disk {c R : ℝ} (hc : 1 < c) (hr : 0 < R) (hrc : R < c)
    (h : ∀ s : ℂ, ‖(c:ℂ)-s‖ ≤ R → regularZeta K s ≠ 0) :
    ∃ B : ℝ, ∀ n : ℕ, -momentDeficit K c R n ≤ B := by
  have hd : DifferentiableOn ℂ (bufferedReading K c R 0) (Metric.closedBall 0 R) := by
    intro z hz
    have hle : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall] using hz
    have hs : 0 < ((c:ℂ)-z).re := by
      rw [sub_re,ofReal_re]
      linarith [re_le_norm z]
    have hn := h (c-z) (by rwa [sub_sub_cancel])
    have hf := regularZeta_analytic K ((c:ℂ)-z) hs
    have hg : AnalyticAt ℂ (primeBoundary K) ((c:ℂ)-z) := (hf.deriv.div hf hn).neg
    rw [show bufferedReading K c R 0 = (fun w : ℂ => primeBoundary K (c-w)) by
      funext w; simp [bufferedReading]]
    exact (hg.differentiableAt.comp z
      (show DifferentiableAt ℂ (fun w : ℂ => (c:ℂ)-w) z by fun_prop)).differentiableWithinAt
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:ℂ) R).exists_bound_of_continuousOn hd.continuousOn
  refine ⟨M*R, fun n => ?_⟩
  have hb := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr
    (hd.diffContOnCl_ball (Set.Subset.refl _))
    (fun z hz => hM z (Metric.sphere_subset_closedBall hz))
  have hx : logMoment K c n = ((∑' j, momentTerm K c n j : ℝ) : ℂ) := by
    rw [ofReal_tsum, (logMoment_hasSum K hc n).tsum_eq]
  rw [bufferedReading_jet K hc hr, hx, Nat.cast_zero, zero_mul, add_zero] at hb
  have he : ((∑' j, momentTerm K c n j : ℝ) : ℂ) - n.factorial / ((c:ℂ)-1)^(n+1) =
      (((∑' j, momentTerm K c n j) - (n.factorial:ℝ)/(c-1)^(n+1) : ℝ) : ℂ) := by push_cast; rfl
  rw [he, norm_real, Real.norm_eq_abs] at hb
  rw [momentDeficit, ← neg_div, div_le_iff₀ (by positivity)]
  have hh := (abs_le.mp hb).2
  rw [show M*R*((n.factorial:ℝ)/R^(n+1)) = n.factorial*M/R^n by
    rw [pow_succ]; field_simp]
  linarith

theorem primeWindow_upper_of_regular_disk {c R S : ℝ} (hc : 1 < c)
    (hr : 0 < R) (hs : R < S) (hsc : S < c)
    (h : ∀ s : ℂ, ‖(c:ℂ)-s‖ ≤ S → regularZeta K s ≠ 0) :
    ∀ᶠ n : ℕ in atTop, primeWindowMoment K c n ≤
      (n.factorial:ℝ)/(c-1)^(n+1) + n.factorial/R^(n+1) := by
  have hp := hr.trans hs
  obtain ⟨B,hB⟩ := momentExcess_of_regular_disk K hc hp hsc h
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr.le hp.le)
    ((div_lt_one hp).mpr hs)
  have he : Tendsto (fun n : ℕ => (R/S)^(n+1)*B) atTop (𝓝 0) := by
    simpa only [pow_succ,zero_mul] using (ht.mul_const (R/S)).mul_const B
  filter_upwards [he.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with n hn
  have ha := mul_le_mul_of_nonneg_left (hB n) (by positivity : 0 ≤ (R/S)^(n+1))
  rw [mul_neg,← momentDeficit_rescale K hr hp c n] at ha
  have hu : -momentDeficit K c R n < 1 := lt_of_le_of_lt ha hn
  rw [momentDeficit,← neg_div,div_lt_iff₀ (by positivity),one_mul] at hu
  exact ((primeWindowMoment_le K c n).trans (windowMoment_le K hc n)).trans (by linarith)

end FormalDerivativeRiemann.Dedekind
