import FormalDerivativeRiemann.DedekindHeightBox

/-!
# 正则化 ζ 在有限高度的有效下界：用边界最小值和导数上界给出宽度
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex Filter Topology Asymptotics MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem regularZeta_boundary_min {T : ℝ} (hT : 0 ≤ T) :
    ∃ m : ℝ, 0 < m ∧ ∀ z : ℂ, z.re = 1 → |z.im| ≤ T → m ≤ ‖regularZeta K z‖ := by
  let S := heightBox T ∩ {z : ℂ | z.re = 1}
  have hc : IsCompact S := (heightBox_compact T).inter_right (isClosed_eq continuous_re continuous_const)
  have hne : S.Nonempty := ⟨1, by
    change (1 : ℂ) ∈ heightBox T ∧ (1 : ℂ).re = 1
    simp [heightBox, hT] <;> norm_num⟩
  have hf : ContinuousOn (fun z => ‖regularZeta K z‖) S := by
    intro z hz
    exact (regularZeta_analytic K z (heightBox_pos hz.1)).continuousAt.norm.continuousWithinAt
  obtain ⟨z,hz,hmin⟩ := hc.exists_isMinOn hne hf
  refine ⟨‖regularZeta K z‖, norm_pos_iff.mpr (regularZeta_nonzero K
    (show z.re = 1 from hz.2).ge), fun w hw hi => hmin ?_⟩
  exact ⟨⟨by rw [hw]; norm_num, abs_le.mp hi⟩,hw⟩

theorem regularZeta_lower_horizontal {T m M : ℝ}
    (hm : ∀ z : ℂ, z.re = 1 → |z.im| ≤ T → m ≤ ‖regularZeta K z‖)
    (hd : ∀ z ∈ heightBox T, ‖deriv (regularZeta K) z‖ ≤ M)
    {s : ℂ} (hs : s.re ∈ Set.Icc (1/2 : ℝ) 2) (hi : |s.im| ≤ T) :
    m - M * |1 - s.re| ≤ ‖regularZeta K s‖ := by
  let w := s + ((1-s.re : ℝ) : ℂ)
  have hw : w.re = 1 := by simp [w]
  have hwi : w.im = s.im := by simp [w]
  have hw' := hm w hw (by rwa [hwi])
  have hb : w ∈ heightBox T := ⟨by rw [hw]; norm_num, by rw [hwi]; exact abs_le.mp hi⟩
  have h := regularZeta_variation K hd (z := s) ⟨hs, abs_le.mp hi⟩ hb
  have he : ‖w-s‖ = |1-s.re| := by rw [show w-s = ((1-s.re : ℝ) : ℂ) by unfold w; ring,
    Complex.norm_real, Real.norm_eq_abs]
  rw [he] at h
  linarith only [hw',h,norm_sub_norm_le (regularZeta K w) (regularZeta K s)]

theorem regularZeta_lower_band {T m M : ℝ} (hM : 0 < M)
    (hm : ∀ z : ℂ, z.re = 1 → |z.im| ≤ T → m ≤ ‖regularZeta K z‖)
    (hd : ∀ z ∈ heightBox T, ‖deriv (regularZeta K) z‖ ≤ M)
    {s : ℂ} (hs : |1-s.re| ≤ min (1/2) (m/(2*M))) (hi : |s.im| ≤ T) :
    m/2 ≤ ‖regularZeta K s‖ := by
  obtain ⟨hx,hy⟩ := le_min_iff.mp hs
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  have hb : s.re ∈ Set.Icc (1/2 : ℝ) 2 := ⟨by linarith,by linarith⟩
  have h := (le_div_iff₀ (by positivity : 0 < 2*M)).mp hy
  linarith only [h,regularZeta_lower_horizontal K hm hd hb hi]

end FormalDerivativeRiemann.Dedekind
