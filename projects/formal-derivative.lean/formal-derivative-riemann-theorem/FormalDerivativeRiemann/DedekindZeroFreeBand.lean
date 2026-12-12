import FormalDerivativeRiemann.DedekindBoundaryBand

/-!
# 任意数域有限高度上的无零点带及正则对数导数界
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex Filter Topology Asymptotics MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem primeBoundary_band_bound {T m M : ℝ} (hM : 0 < M) (hm0 : 0 < m)
    (hm : ∀ z : ℂ, z.re = 1 → |z.im| ≤ T → m ≤ ‖regularZeta K z‖)
    (hd : ∀ z ∈ heightBox T, ‖deriv (regularZeta K) z‖ ≤ M)
    {s : ℂ} (hs : |1-s.re| ≤ min (1/2) (m/(2*M))) (hi : |s.im| ≤ T) :
    regularZeta K s ≠ 0 ∧ AnalyticAt ℂ (primeBoundary K) s ∧
      ‖primeBoundary K s‖ ≤ 2*M/m := by
  have hl := regularZeta_lower_band K hM hm hd hs hi
  have hn : regularZeta K s ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hl)
  obtain ⟨hx,hy⟩ := abs_le.mp (le_min_iff.mp hs).1
  have hb : s ∈ heightBox T := ⟨⟨by linarith,by linarith⟩,abs_le.mp hi⟩
  have ha := regularZeta_analytic K s (heightBox_pos hb)
  refine ⟨hn,(ha.deriv.div ha hn).neg,?_⟩
  rw [primeBoundary, norm_neg, logDeriv_apply, norm_div]
  refine (div_le_div_of_nonneg_right (hd s hb) (norm_nonneg _)).trans ?_
  refine (div_le_div_of_nonneg_left hM.le (by positivity : 0 < m/2) hl).trans (le_of_eq ?_)
  ring

theorem regularZeta_finite_band {T : ℝ} (hT : 0 ≤ T) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ ∀ s : ℂ, |1 - s.re| ≤ δ → |s.im| ≤ T →
      regularZeta K s ≠ 0 ∧ AnalyticAt ℂ (primeBoundary K) s ∧
        ‖primeBoundary K s‖ ≤ δ⁻¹ := by
  obtain ⟨m,hm0,hm⟩ := regularZeta_boundary_min K hT
  obtain ⟨M,hM,h⟩ := heightBox_bounds K T
  have hp := zero_lt_one.trans_le hM
  let δ := min (1/2) (m/(2*M))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  refine ⟨δ,hδ,min_le_left _ _,fun s hs hi => ?_⟩
  obtain ⟨hn,ha,hu⟩ := primeBoundary_band_bound K hp hm0 hm
    (fun z hz => (h z hz).2) hs hi
  refine ⟨hn,ha,hu.trans ?_⟩
  rw [← inv_div]
  exact inv_anti₀ hδ (min_le_right _ _)

theorem continuedZeta_zero_free_band {T : ℝ} (hT : 0 ≤ T) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ ∀ s : ℂ, 1-δ ≤ s.re → |s.im| ≤ T →
      s ≠ 1 → continuedZeta K s ≠ 0 := by
  obtain ⟨δ,hδ,hδ',h⟩ := regularZeta_finite_band K hT
  refine ⟨δ,hδ,hδ',fun s hs hi hn => ?_⟩
  rcases le_total 1 s.re with hr | hr
  · exact continuedZeta_ne_zero_of_one_le K hr hn
  have hz := (h s (by rw [abs_of_nonneg (sub_nonneg.mpr hr)]; linarith) hi).1
  rw [(regularZeta_near K hn).eq_of_nhds] at hz
  exact right_ne_zero_of_mul hz

end FormalDerivativeRiemann.Dedekind
