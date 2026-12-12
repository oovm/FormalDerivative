import FormalDerivativeRiemann.DedekindPrimeIdealMean

/-!
# 有限高度矩形内的正则化 ζ 及其导数
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex Filter Topology Asymptotics MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

def heightBox (T : ℝ) : Set ℂ :=
  {s | s.re ∈ Set.Icc (1/2 : ℝ) 2 ∧ s.im ∈ Set.Icc (-T) T}

theorem heightBox_compact (T : ℝ) : IsCompact (heightBox T) :=
  isCompact_Icc.reProdIm isCompact_Icc

theorem heightBox_convex (T : ℝ) : Convex ℝ (heightBox T) := by
  have hr : Convex ℝ {s : ℂ | s.re ∈ Set.Icc (1/2 : ℝ) 2} :=
    (convex_halfSpace_ge reLm.isLinear (1/2 : ℝ)).inter (convex_halfSpace_le reLm.isLinear 2)
  have hi : Convex ℝ {s : ℂ | s.im ∈ Set.Icc (-T) T} :=
    (convex_halfSpace_ge imLm.isLinear (-T)).inter (convex_halfSpace_le imLm.isLinear T)
  exact hr.inter hi

theorem heightBox_pos {T : ℝ} {s : ℂ} (hs : s ∈ heightBox T) : 0 < s.re :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) hs.1.1

theorem heightBox_bounds (T : ℝ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ z ∈ heightBox T,
      ‖regularZeta K z‖ ≤ M ∧ ‖deriv (regularZeta K) z‖ ≤ M := by
  have ha : AnalyticOnNhd ℂ (regularZeta K) (heightBox T) :=
    fun _ hz => regularZeta_analytic K _ (heightBox_pos hz)
  obtain ⟨A,hA⟩ := (heightBox_compact T).exists_bound_of_continuousOn ha.continuousOn
  obtain ⟨B,hB⟩ := (heightBox_compact T).exists_bound_of_continuousOn
    (show ContinuousOn (deriv (regularZeta K)) (heightBox T) from
      fun z hz => (ha z hz).deriv.continuousAt.continuousWithinAt)
  refine ⟨max 1 (max A B), le_max_left _ _, fun z hz => ⟨?_,?_⟩⟩
  · exact (hA z hz).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hB z hz).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem regularZeta_variation {T M : ℝ}
    (hd : ∀ z ∈ heightBox T, ‖deriv (regularZeta K) z‖ ≤ M)
    {z w : ℂ} (hz : z ∈ heightBox T) (hw : w ∈ heightBox T) :
    ‖regularZeta K w - regularZeta K z‖ ≤ M * ‖w - z‖ :=
  (heightBox_convex T).norm_image_sub_le_of_norm_deriv_le
    (fun s hs => (regularZeta_analytic K s (heightBox_pos hs)).differentiableAt) hd hz hw

end FormalDerivativeRiemann.Dedekind
