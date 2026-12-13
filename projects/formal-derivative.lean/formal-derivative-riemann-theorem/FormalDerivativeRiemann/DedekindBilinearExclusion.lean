import FormalDerivativeRiemann.DedekindBilinearTransform
import FormalDerivativeRiemann.DedekindLogPole

/-! Use the regular product on a connected region bypassing 1.
The input zeta continuation need not be the one built from ideal cones. -/
namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem bilinear_exclusion {a : ℝ} (ha : 1/2 ≤ a)
    {F Z : ℂ → ℂ} (hf : AnalyticOnNhd ℂ F {s | a < s.re})
    (hm : ∀ s : ℂ, 1 < s.re → F s = s * mellin (bilinearStep K) (-s))
    (hz : DifferentiableOn ℂ Z ({1}ᶜ : Set ℂ))
    (he : ∀ s : ℂ, 1 < s.re → Z s = dedekindZeta K s)
    {ρ : ℂ} (hr : a < ρ.re) (hl : ρ.re < 1) : Z ρ ≠ 0 := by
  let H := fun s : ℂ => (2 * (Z (2*s))⁻¹ - F s) * Z s
  have hZ := hz.analyticOnNhd isOpen_compl_singleton
  have twice (s : ℂ) (h : a < s.re) : 1 < (2*s).re := by
    simp only [mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
    linarith
  have hol : AnalyticOnNhd ℂ H (readoutRegion a) := by
    intro s hs
    obtain ⟨hs',hne⟩ := readoutRegion_spec hs
    have hd := twice s hs'
    have h₂ : 2*s ≠ 1 := by intro heq; rw [heq,one_re] at hd; exact lt_irrefl _ hd
    have hu : Z (2*s) ≠ 0 := by rw [he _ hd]; exact dedekindZeta_ne_zero K hd
    have hc : AnalyticAt ℂ (fun z : ℂ => Z (2*z)) s :=
      (hZ _ h₂).comp (f := fun z : ℂ => 2*z) (analyticAt_const.mul analyticAt_id)
    exact ((analyticAt_const.mul (hc.inv hu)).sub (hf s hs')).mul (hZ _ hne)
  have hp : (2+I : ℂ) ∈ readoutRegion a :=
    Or.inl ⟨by simp; linarith,by simp⟩
  have near : H =ᶠ[𝓝 (2+I)] fun _ => (1:ℂ) := by
    filter_upwards [show ∀ᶠ z : ℂ in 𝓝 (2+I), 1 < z.re from
      (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)] with z h
    have hd := twice z (by linarith)
    unfold H
    rw [hm z h, bilinearStep_transform K h, he z h, he _ hd, continuedZeta_eq_series K hd,
      continuedZeta_eq_series K h, sub_sub_cancel, inv_mul_cancel₀ (dedekindZeta_ne_zero K h)]
  have eq : H ρ = 1 :=
    hol.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (readoutRegion_preconnected hr hl) hp near (Or.inr ⟨hr,hl⟩)
  intro bad
  unfold H at eq
  rw [bad,mul_zero] at eq
  exact zero_ne_one eq

end FormalDerivativeRiemann.Dedekind
