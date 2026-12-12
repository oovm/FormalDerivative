import FormalDerivativeRiemann.DedekindSafeBox

/-!
# 单个固定尺度上的格点读数给出有限高度无零点带
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex Filter Topology Asymptotics MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem cauchyBox_pole_distance {H : ℝ} {z : ℂ} (hz : z ∈ cauchyBox H) :
    ‖z-1‖ ≤ H + 3/2 := by
  obtain ⟨⟨hx,hx'⟩,hy,hy'⟩ := hz
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  rw [sub_re, sub_im, one_re, one_im, sub_zero]
  have hr : |z.re-1| ≤ 5/4 := abs_le.mpr ⟨by linarith,by linarith⟩
  linarith [abs_le.mpr (And.intro hy hy')]

theorem regularZeta_box_of_readout (W : LogWeight K) {m : ℕ} (hm : 1 < m)
    {R H A : ℝ} (hR : 0 ≤ R) (hH : R + Real.pi / Real.log (↑(m ^ Module.finrank ℚ K : ℕ) : ℝ) ≤ H)
    (h : ∀ z ∈ cauchyBox H, ‖smoothReadout W m (Module.finrank ℚ K) z‖ ≤ A) :
    ∀ z ∈ cauchyBox R, ‖regularZeta K z‖ ≤ (H+3/2) * (4*A) := by
  obtain ⟨T,⟨hr,ht⟩,hd⟩ := exists_zetaScale_box K hm hR
  intro w hw
  refine regularZeta_frontier_bound K ?_ w (cauchyBox_mono hr hw)
  intro z hz
  have hmem := (cauchyBox_compact T).isClosed.frontier_subset hz
  have hbig := cauchyBox_mono (ht.trans hH) hmem
  have hs : 0 < z.re := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/4) hbig.1.1
  have hl := hd z hz
  have hn : zetaScale K m z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hl)
  have hne : z ≠ 1 := by
    intro he
    apply hn
    rw [he, zetaScale, dilationFactor_eq_sub_pow (Nat.one_lt_pow Module.finrank_pos.ne' hm)]
    simp
  rw [(regularZeta_near K hne).eq_of_nhds, continuedZeta_eq_readout K W hs hne hm hn,
    norm_mul, norm_div]
  refine mul_le_mul (cauchyBox_pole_distance hbig) ?_ (by positivity)
    ((norm_nonneg _).trans (cauchyBox_pole_distance hbig))
  have ha := h z hbig
  have ha' := (norm_nonneg _).trans ha
  rw [div_le_iff₀ (norm_pos_iff.mpr hn)]
  nlinarith [mul_le_mul_of_nonneg_left hl ha']

theorem continuedZeta_band_of_readout (W : LogWeight K) {m : ℕ} (hm : 1 < m)
    {T H A : ℝ} (hT : 0 ≤ T)
    (hH : 2*T + Real.pi / Real.log (↑(m ^ Module.finrank ℚ K : ℕ) : ℝ) ≤ H) (hA : 0 < A)
    (h : ∀ z ∈ cauchyBox H, ‖smoothReadout W m (Module.finrank ℚ K) z‖ ≤ A)
    {s : ℂ} (hs : 1 - residueBandWidth K (4*((H+3/2)*(4*A))) ≤ s.re)
    (hi : |s.im| ≤ T) (hn : s ≠ 1) : continuedZeta K s ≠ 0 := by
  have hq : 1 < m ^ Module.finrank ℚ K := Nat.one_lt_pow Module.finrank_pos.ne' hm
  have hl : 0 < Real.log (↑(m ^ Module.finrank ℚ K : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast hq)
  have hh : 0 ≤ H := le_trans (by positivity) hH
  exact continuedZeta_band_of_value_bound K (by positivity)
    (regularZeta_box_of_readout K W hm (by positivity) hH h) hs hi hn

end FormalDerivativeRiemann.Dedekind
