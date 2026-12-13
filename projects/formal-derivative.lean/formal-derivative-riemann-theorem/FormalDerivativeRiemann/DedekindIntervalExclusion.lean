import FormalDerivativeRiemann.DedekindWindowAnalytic

/-! A bound on full real intervals, without a frequency or an absolute
value inside the integral, excludes zeros of every matching continuation. -/
namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

noncomputable def bilinearInterval (x : ℝ) : ℂ :=
  ∫ t in x..2*x, bilinearStep K t

theorem bilinearInterval_scale {x : ℝ} (hx : 0 < x) :
    scaleWindow (bilinearStep K) x = x⁻¹ • bilinearInterval K x := by
  unfold scaleWindow bilinearInterval
  rw [← intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2)]
  simpa only [mul_one,one_mul,mul_comm x] using
    (intervalIntegral.integral_comp_mul_left (a := 1) (b := 2) (bilinearStep K) hx.ne')

theorem bilinearInterval_exclusion {a : ℝ} (ha : 1/2 ≤ a)
    (h : bilinearInterval K =O[atTop] fun x => x^(1+a))
    {Z : ℂ → ℂ} (hz : DifferentiableOn ℂ Z ({1}ᶜ : Set ℂ))
    (he : ∀ s : ℂ, 1 < s.re → Z s = dedekindZeta K s)
    {ρ : ℂ} (hr : a < ρ.re) (hl : ρ.re < 1) : Z ρ ≠ 0 := by
  have hw : scaleWindow (bilinearStep K) =O[atTop] fun x => x^a := by
    obtain ⟨C,hC⟩ := h.bound
    apply IsBigO.of_bound C
    filter_upwards [hC,eventually_gt_atTop (0:ℝ)] with x h' hx
    rw [bilinearInterval_scale K hx,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hx).le]
    refine (mul_le_mul_of_nonneg_left h' (inv_pos.mpr hx).le).trans ?_
    rw [Real.rpow_add hx,Real.rpow_one,norm_mul,Real.norm_of_nonneg hx.le,
      mul_left_comm,← mul_assoc x⁻¹, inv_mul_cancel₀ hx.ne', one_mul]
  let F := fun z : ℂ => z * mellin (scaleWindow (bilinearStep K)) (-z) / windowFactor z
  apply bilinear_exclusion K ha (F := F) _ _ hz he hr hl
  · intro z h'
    have hz' : a < z.re := h'
    have hf := windowFactor_regular (s := z) (by linarith)
    exact (analyticAt_id.mul (bilinearWindow_analytic K hw hz')).div hf.1 hf.2
  · intro z h'
    unfold F
    rw [(bilinearWindow_transform K h').2,mul_left_comm,
      mul_div_cancel_left₀ _ (windowFactor_regular (s := z) (by linarith)).2]

theorem bilinearInterval_exceeds {a : ℝ} (ha : 1/2 ≤ a)
    {Z : ℂ → ℂ} (hz : DifferentiableOn ℂ Z ({1}ᶜ : Set ℂ))
    (he : ∀ s : ℂ, 1 < s.re → Z s = dedekindZeta K s)
    {ρ : ℂ} (hr : a < ρ.re) (hl : ρ.re < 1) (hρ : Z ρ = 0) (C : ℝ) :
    ∃ᶠ x : ℝ in atTop, C * x^(1+a) < ‖bilinearInterval K x‖ := by
  by_contra h
  apply bilinearInterval_exclusion K ha _ hz he hr hl hρ
  apply IsBigO.of_bound C
  filter_upwards [not_frequently.mp h,eventually_gt_atTop (0:ℝ)] with x h' hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)]
  exact le_of_not_gt h'

end FormalDerivativeRiemann.Dedekind
