import FormalDerivativeRiemann.DedekindMomentHalfPlane

/-!
# 右半带无零点与素理想幂对数矩单侧下界等价
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex Filter Topology Asymptotics MeasureTheory
open scoped ComplexOrder
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem momentDeficit_of_cauchy {c R : ℝ} (hc : 1 < c) (hr : 0 < R)
    (h : DifferentiableOn ℂ (bufferedReading K c R 0) (Metric.closedBall 0 R)) :
    ∃ B : ℝ, ∀ n : ℕ, momentDeficit K c R n ≤ B := by
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:ℂ) R).exists_bound_of_continuousOn h.continuousOn
  refine ⟨M*R, fun n => ?_⟩
  have hb := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr
    (h.diffContOnCl_ball (Set.Subset.refl _))
    (fun z hz => hM z (Metric.sphere_subset_closedBall hz))
  have hx : logMoment K c n = ((∑' j, momentTerm K c n j : ℝ) : ℂ) := by
    rw [ofReal_tsum, (logMoment_hasSum K hc n).tsum_eq]
  rw [bufferedReading_jet K hc hr, hx, Nat.cast_zero, zero_mul, add_zero] at hb
  have he : ((∑' j, momentTerm K c n j : ℝ) : ℂ) - n.factorial / ((c:ℂ)-1)^(n+1) =
      (((∑' j, momentTerm K c n j) - (n.factorial:ℝ)/(c-1)^(n+1) : ℝ) : ℂ) := by push_cast; rfl
  rw [he, norm_real, Real.norm_eq_abs] at hb
  rw [momentDeficit, div_le_iff₀ (by positivity)]
  have hh := (abs_le.mp hb).1
  rw [show M*R*((n.factorial:ℝ)/R^(n+1)) = n.factorial*M/R^n by
    rw [pow_succ]; field_simp]
  linarith

theorem momentDeficit_of_zero_free
    (h : ∀ ρ : ℂ, 1/2 < ρ.re → ρ ≠ 1 → continuedZeta K ρ ≠ 0)
    {a c : ℝ} (ha : 1/2 < a) (hc : 1 < c) (hac : a < c) :
    ∃ B : ℝ, ∀ n : ℕ, momentDeficit K c (c-a) n ≤ B := by
  apply momentDeficit_of_cauchy K hc (sub_pos.mpr hac)
  intro z hz
  have hle : ‖z‖ ≤ c-a := by simpa [Metric.mem_closedBall] using hz
  have hr : 1/2 < ((c:ℂ)-z).re := by
    rw [sub_re, ofReal_re]
    linarith [re_le_norm z]
  have hn : regularZeta K (c-z) ≠ 0 := by
    by_cases he : (c:ℂ)-z = 1
    · rw [he]; exact regularZeta_nonzero K (by simp)
    rw [(regularZeta_near K he).eq_of_nhds]
    exact mul_ne_zero (sub_ne_zero.mpr he) (h _ hr he)
  have hf := regularZeta_analytic K ((c:ℂ)-z) (show 0 < ((c:ℂ)-z).re by linarith)
  have hg : AnalyticAt ℂ (primeBoundary K) ((c:ℂ)-z) := (hf.deriv.div hf hn).neg
  rw [show bufferedReading K c (c-a) 0 = (fun w : ℂ => primeBoundary K (c-w)) by
    funext w; simp [bufferedReading]]
  exact (hg.differentiableAt.comp z
    (show DifferentiableAt ℂ (fun w : ℂ => (c:ℂ)-w) z by fun_prop)).differentiableWithinAt

theorem right_half_iff_moment_lower :
    (∀ ρ : ℂ, 1/2 < ρ.re → ρ ≠ 1 → continuedZeta K ρ ≠ 0) ↔
    ∀ a : ℝ, 1/2 < a → ∃ᶠ c : ℕ in atTop, ∃ B : ℝ,
      ∀ᶠ n in atTop, momentDeficit K c (c-a) n ≤ B := by
  constructor
  · intro h a ha
    apply Eventually.frequently
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop a),
      eventually_gt_atTop (1:ℕ)] with c hac hc
    obtain ⟨B,hB⟩ := momentDeficit_of_zero_free K h ha (by exact_mod_cast hc) hac
    exact ⟨B,Eventually.of_forall hB⟩
  · intro h ρ hr hn
    obtain ⟨a,ha,hρ⟩ := exists_between hr
    exact continuedZeta_ne_zero_of_moment_lower K (by linarith : 0 ≤ a) (h a ha) hρ hn

end FormalDerivativeRiemann.Dedekind
