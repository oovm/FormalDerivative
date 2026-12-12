import FormalDerivativeRiemann.DedekindReflectedGap

/-!
# 仅以类数公式的留数与双倍高度矩形上界表示的无零点带
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex Filter Topology Asymptotics MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

noncomputable def residueBandWidth (M : ℝ) : ℝ :=
  min (1/2) ((dedekindZeta_residue K)^5 / (32*M^13))

theorem residueBandWidth_pos {M : ℝ} (hM : 0 < M) : 0 < residueBandWidth K M := by
  have hr := dedekindZeta_residue_pos K
  exact lt_min (by norm_num) (by positivity)

theorem continuedZeta_band_of_bound {T M : ℝ} (hM : 0 < M)
    (h : ∀ z ∈ heightBox (2*T), ‖regularZeta K z‖ ≤ M ∧ ‖deriv (regularZeta K) z‖ ≤ M)
    {s : ℂ} (hs : 1 - residueBandWidth K M ≤ s.re) (hi : |s.im| ≤ T) (hn : s ≠ 1) :
    continuedZeta K s ≠ 0 := by
  rcases le_or_gt 1 s.re with hr | hr
  · exact continuedZeta_ne_zero_of_one_le K hr hn
  intro hz
  have hb : 1/2 ≤ s.re := by
    have hle : residueBandWidth K M ≤ 1/2 := min_le_left _ _
    linarith
  have hgap := continuedZeta_zero_distance K hM h hb hr hi hz
  have hrad : 2 * residueBandWidth K M ≤ (dedekindZeta_residue K)^5 / (16*M^13) := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    exact le_of_eq (by ring)
  linarith only [hgap,hrad,hs,residueBandWidth_pos K hM]

theorem continuedZeta_residue_band (T : ℝ) :
    ∃ M : ℝ, 1 ≤ M ∧ 0 < residueBandWidth K M ∧
      (∀ z ∈ heightBox (2*T), ‖regularZeta K z‖ ≤ M ∧ ‖deriv (regularZeta K) z‖ ≤ M) ∧
      ∀ s : ℂ, 1 - residueBandWidth K M ≤ s.re → |s.im| ≤ T → s ≠ 1 →
        continuedZeta K s ≠ 0 := by
  obtain ⟨M,hM,h⟩ := heightBox_bounds K (2*T)
  have hp := zero_lt_one.trans_le hM
  exact ⟨M,hM,residueBandWidth_pos K hp,h,fun _ => continuedZeta_band_of_bound K hp h⟩

end FormalDerivativeRiemann.Dedekind
