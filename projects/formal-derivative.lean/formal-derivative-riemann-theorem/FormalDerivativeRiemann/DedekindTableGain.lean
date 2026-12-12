import FormalDerivativeRiemann.DedekindTableLower

/-!
# 任意预先指定的 A/c 增益：先固定高度 2√A，再放大中心
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex Filter Topology Asymptotics MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem regularZeta_disks_of_gain {A : ℝ} (hA : 0 < A) :
    ∀ᶠ c : ℝ in atTop, 4 < c ∧ 2*A/c ≤ 1/2 ∧
      ∀ s : ℂ, ‖(c:ℂ)-s‖ ≤ c-1+2*A/c → regularZeta K s ≠ 0 := by
  obtain ⟨δ,hd,hδ,h⟩ := regularZeta_finite_band K (Real.sqrt_nonneg (4*A))
  filter_upwards [eventually_gt_atTop 4, eventually_ge_atTop (2*A/δ)] with c hc hh
  have hp : 0 < c := by linarith
  have hw : 2*A/c ≤ δ := (div_le_iff₀ hp).mpr (by
    rw [mul_comm δ c]; exact (div_le_iff₀ hd).mp hh)
  have hw' : 0 < 2*A/c := by positivity
  refine ⟨hc,hw.trans hδ,fun s hs => ?_⟩
  rcases le_total 1 s.re with hr | hr
  · exact regularZeta_nonzero K hr
  have hx := (Complex.re_le_norm ((c:ℂ)-s)).trans hs
  rw [sub_re,ofReal_re] at hx
  have hi : |s.im| ≤ Real.sqrt (4*A) := by
    have hh' := pow_le_pow_left₀ (norm_nonneg _) hs 2
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sub_re, ofReal_re,
      sub_im, ofReal_im, zero_sub, neg_mul_neg] at hh'
    have hb : (c-1)^2 ≤ (c-s.re)^2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    have ht : (2*A/c)^2 ≤ 2*(2*A/c) := by nlinarith
    have he : c * (2*A/c) = 2*A := mul_div_cancel₀ _ hp.ne'
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    nlinarith
  exact (h s (by rw [abs_of_nonneg (sub_nonneg.mpr hr)]; linarith) hi).1

variable {K} {ι : Type*} [Fintype ι] (b : Module.Basis ι ℤ (𝓞 K))

def TableGain (c g : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, (n.factorial:ℝ)/(c-1)^(n+1) - n.factorial/(c-1+g)^(n+1) ≤
    tableMoment b c n

theorem tableGain_inverse_center {A : ℝ} (hA : 0 < A) :
    ∀ᶠ c : ℝ in atTop, TableGain b c (A/c) := by
  filter_upwards [regularZeta_disks_of_gain K hA] with c hc
  obtain ⟨hc,hg,hd⟩ := hc
  have hp : 0 < c := by linarith
  have hA' : 0 < A/c := by positivity
  have he : 2*A/c = 2*(A/c) := by ring
  obtain ⟨B,hB⟩ := momentDeficit_of_regular_disk K (by linarith : 1 < c)
    (by linarith : 0 < c-1+2*A/c) (by linarith) hd
  have hu := primeWindow_lower_of_moment_bound K hc (by linarith : 1/2 < 1-A/c)
    (by linarith) (by linarith : c-(1-A/c) < c-1+2*A/c) hB
  simpa only [TableGain,primeWindowMoment_eq_table b,
    show c-(1-A/c) = c-1+A/c by ring] using hu

end FormalDerivativeRiemann.Dedekind
