import FormalDerivativeRiemann.DedekindPrimeTableMoment

/-!
# 高度一的无零点带同时控制所有实中心的扩张圆盘
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex Filter Topology Asymptotics MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem tangent_disk_height {c δ : ℝ} (hc : 1 < c) (hd : 0 ≤ δ) (hδ : δ ≤ 1/2)
    {s : ℂ} (hs : ‖(c:ℂ)-s‖ ≤ c-1+δ/c) (hr : s.re ≤ 1) :
    1-δ ≤ s.re ∧ |s.im| ≤ 1 := by
  have hcp := zero_lt_one.trans hc
  have hpos := div_nonneg hd hcp.le
  have hle := (div_le_self hd hc.le)
  have hx := (Complex.re_le_norm ((c:ℂ)-s)).trans hs
  rw [sub_re,ofReal_re] at hx
  refine ⟨by linarith,?_⟩
  have hh := pow_le_pow_left₀ (norm_nonneg _) hs 2
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sub_re, ofReal_re,
    sub_im, ofReal_im, zero_sub, neg_mul_neg] at hh
  have hb : (c-1)^2 ≤ (c-s.re)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have hi : (δ/c)^2 ≤ 2*(δ/c) := by nlinarith
  have he : c * (δ/c) = δ := mul_div_cancel₀ _ hcp.ne'
  apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
  rw [sq_abs]
  nlinarith

theorem regularZeta_tangent_disks :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ ∀ c : ℝ, 1 < c → ∀ s : ℂ,
      ‖(c:ℂ)-s‖ ≤ c-1+δ/c → regularZeta K s ≠ 0 := by
  obtain ⟨δ,hd,hδ,h⟩ := regularZeta_finite_band K (by norm_num : (0:ℝ) ≤ 1)
  refine ⟨δ,hd,hδ,fun c hc s hs => ?_⟩
  rcases le_total 1 s.re with hr | hr
  · exact regularZeta_nonzero K hr
  obtain ⟨hl,hi⟩ := tangent_disk_height hc hd.le hδ hs hr
  exact (h s (by rw [abs_of_nonneg (sub_nonneg.mpr hr)]; linarith) hi).1

theorem momentDeficit_of_regular_disk {c R : ℝ} (hc : 1 < c) (hr : 0 < R) (hrc : R < c)
    (h : ∀ s : ℂ, ‖(c:ℂ)-s‖ ≤ R → regularZeta K s ≠ 0) :
    ∃ B : ℝ, ∀ n : ℕ, momentDeficit K c R n ≤ B := by
  apply momentDeficit_of_cauchy K hc hr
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

theorem momentDeficit_tangent_bound :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ ∀ c : ℝ, 1 < c → ∃ B : ℝ, ∀ n : ℕ,
      momentDeficit K c (c-1+δ/c) n ≤ B := by
  obtain ⟨δ,hd,hδ,h⟩ := regularZeta_tangent_disks K
  refine ⟨δ,hd,hδ,fun c hc => ?_⟩
  have hp := div_pos hd (zero_lt_one.trans hc)
  have hle := div_le_self hd.le hc.le
  exact momentDeficit_of_regular_disk K hc (by linarith) (by linarith) (h c hc)

end FormalDerivativeRiemann.Dedekind
