import FormalDerivativeRiemann.DedekindBandCeiling
import FormalDerivativeElementary.LogDerivDisk

/-!
# 给正则 ζ 乘上仅在圆周有极点的因子，以容纳对数矩的负误差
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex Filter Topology Asymptotics MeasureTheory
open scoped ComplexOrder
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

noncomputable def bufferedReading (c R : ℝ) (m : ℕ) (z : ℂ) : ℂ :=
  primeBoundary K (c-z) + (m:ℂ) * ((R:ℂ)-z)⁻¹

theorem regularZeta_disk_of_buffer {c R : ℝ} (hc : 1 < c) (hr : 0 < R) (hrc : R ≤ c)
    (m : ℕ) (hp : ∀ n, 0 ≤ iteratedDeriv n (bufferedReading K c R m) 0)
    {z : ℂ} (hz : ‖z‖ < R) : regularZeta K (c-z) ≠ 0 := by
  let a (w : ℂ) := (c:ℂ)-w
  let b (w : ℂ) := (R:ℂ)-w
  let g := regularZeta K ∘ a
  let v := (R:ℂ)^m / regularZeta K c
  let f (w : ℂ) := v * (g w / b w ^ m)
  have h0 : regularZeta K c ≠ 0 := regularZeta_nonzero K (by simpa using hc.le)
  have hR : (R:ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have hv : v ≠ 0 := div_ne_zero (pow_ne_zero _ hR) h0
  have hf₀ : f 0 = 1 := by
    simp only [f,v,g,a,b,Function.comp_apply,sub_zero]
    field_simp
  have hpos (w : ℂ) (hw : w ∈ Metric.ball (0:ℂ) R) : 0 < (a w).re ∧ b w ≠ 0 := by
    have ht : w.re < R := (re_le_norm w).trans_lt (by simpa [Metric.mem_ball] using hw)
    constructor
    · simp only [a,sub_re,ofReal_re]; linarith
    · exact sub_ne_zero.mpr (fun he => ht.ne (by rw [← he, ofReal_re]))
  have hf : DifferentiableOn ℂ f (Metric.ball 0 R) := by
    intro w hw
    obtain ⟨hx,hy⟩ := hpos w hw
    have hg : DifferentiableAt ℂ g w :=
      (regularZeta_analytic K (a w) hx).differentiableAt.comp w (by unfold a; fun_prop)
    exact (((hg.div ((show DifferentiableAt ℂ b w by unfold b; fun_prop).pow m)
      (pow_ne_zero _ hy)).const_mul v)).differentiableWithinAt
  have ha : AnalyticAt ℂ (bufferedReading K c R m) 0 := by
    have hb : AnalyticAt ℂ b 0 := by unfold b; fun_prop
    have hg : AnalyticAt ℂ (primeBoundary K) (a 0) :=
      primeBoundary_analytic K _ (by change 1 ≤ (a 0).re; simpa [a] using hc.le)
    exact (hg.comp (show AnalyticAt ℂ a 0 by unfold a; fun_prop)).add
      (analyticAt_const.mul (hb.inv (by simpa [b] using hR)))
  have he : deriv f =ᶠ[𝓝 0] bufferedReading K c R m * f := by
    have hg₀ : g 0 ≠ 0 := by simpa [g,a] using h0
    have hgc : ContinuousAt g 0 :=
      (regularZeta_analytic K _ (show 0 < (a 0).re by simp [a]; linarith)).continuousAt.comp
        (show ContinuousAt a 0 by unfold a; fun_prop)
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) hr,hgc.eventually_ne hg₀] with w hw hgw
    obtain ⟨hx,hy⟩ := hpos w hw
    have da : HasDerivAt a (-1) w := by simpa [a] using (hasDerivAt_id' w).const_sub (c:ℂ)
    have db : HasDerivAt b (-1) w := by simpa [b] using (hasDerivAt_id' w).const_sub (R:ℂ)
    have dg := (regularZeta_analytic K (a w) hx).differentiableAt
    have hw' : f w ≠ 0 := mul_ne_zero hv (div_ne_zero hgw (pow_ne_zero _ hy))
    have hd : logDeriv f w = bufferedReading K c R m w := by
      rw [show f = fun u => v * (g u / b u ^ m) from rfl, logDeriv_const_mul _ _ hv,
        logDeriv_fun_div (f := g) (g := fun u => b u ^ m) w hgw (pow_ne_zero m hy) (dg.comp w da.differentiableAt)
          (db.differentiableAt.pow m), logDeriv_fun_pow db.differentiableAt]
      rw [show g = regularZeta K ∘ a from rfl, logDeriv_comp dg da.differentiableAt,
        da.deriv, logDeriv_apply b, db.deriv]
      change _ = -logDeriv (regularZeta K) (a w) + (m:ℂ) * (b w)⁻¹
      ring
    exact (div_eq_iff hw').mp hd
  have hne := FormalDerivativeElementary.nonzero_of_log_readings hf hf₀ ha he hp hz
  intro h
  apply hne
  simp [f,g,a,h]

end FormalDerivativeRiemann.Dedekind
