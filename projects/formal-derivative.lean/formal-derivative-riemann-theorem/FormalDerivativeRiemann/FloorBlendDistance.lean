import FormalDerivativeRiemann.FloorBlendZeros

/-!
# 离线零点对所有平衡取整逼近的统一定量障碍
-/

namespace FormalDerivativeRiemann.ClassicalZeta

open Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction
open scoped ArithmeticFunction.vonMangoldt
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {ι : Type*} [Fintype ι] {w : ι → ℂ} {b : ι → ℝ}

noncomputable def blendError (a : ℝ) (w : ι → ℂ) (b : ι → ℝ) : ℝ :=
  ∫ t in Set.Ioi (1 : ℝ), t ^ (-a-1) * ‖1 - floorBlend w b t‖

theorem blendError_integrable
    (hb : ∀ i, 0 < b i ∧ b i ≤ 1) (hbal : ∑ i, w i * (b i : ℂ) = 0) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => t ^ (-a-1) * ‖1 - floorBlend w b t‖)
      (Set.Ioi 1) volume := by
  have h := integrableOn_Ioi_rpow_of_lt (a := -a-1) (by linarith) zero_lt_one
  refine (h.mul_const (1 + ∑ i, ‖w i‖)).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold floorBlend floorCount
    fun_prop
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  have hpos : 0 < t := zero_lt_one.trans ht
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add (le_of_eq norm_one) (floorBlend_bound hb hbal t))) (by positivity)

theorem blend_residual_moment
    (hb : ∀ i, 0 < b i ∧ b i ≤ 1) (hbal : ∑ i, w i * (b i : ℂ) = 0) {ρ : ℂ} (hr : 0 < ρ.re) (hz : riemannZeta ρ = 0) :
    (∫ t in Set.Ioi (1 : ℝ), (t : ℂ)^(-ρ-1) * (1 - floorBlend w b t)) = ρ⁻¹ := by
  have hm := floorBlend_vanishes_at_zero hb hbal hr hz
  unfold mellin at hm
  simp only [smul_eq_mul] at hm
  have hzero (t : ℝ) (ht : t ∉ Set.Ici (1 : ℝ)) :
      (t : ℂ)^(-ρ-1) * floorBlend w b t = 0 := by
    rw [floorBlend_small hb (lt_of_not_ge ht), mul_zero]
  have he : (∫ t in Set.Ioi (1 : ℝ), (t : ℂ)^(-ρ-1) * floorBlend w b t) = 0 := by
    rw [← integral_Ici_eq_integral_Ioi, setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht =>
      hzero t (fun h1 => ht (show (0 : ℝ) < t from zero_lt_one.trans_le
        (show (1 : ℝ) ≤ t from h1))))] at hm
    exact hm
  have hd : (-ρ-1).re < -1 := by rw [sub_re, neg_re, one_re]; linarith
  have hi : IntegrableOn (fun t : ℝ => (t : ℂ)^(-ρ-1) * floorBlend w b t)
      (Set.Ioi 1) volume :=
    (show IntegrableOn (fun t : ℝ => (t : ℂ)^(-ρ-1) • floorBlend w b t)
      (Set.Ioi 0) volume from floorBlend_convergent hb hbal hr).mono_set
        (Set.Ioi_subset_Ioi zero_le_one)
  simp only [mul_sub, mul_one]
  rw [integral_sub (integrableOn_Ioi_cpow_of_lt hd zero_lt_one) hi, he, sub_zero,
    integral_Ioi_cpow_of_lt hd zero_lt_one]
  simp

theorem blendError_lower_of_zero
    (hb : ∀ i, 0 < b i ∧ b i ≤ 1) (hbal : ∑ i, w i * (b i : ℂ) = 0) {ρ : ℂ} (hz : riemannZeta ρ = 0)
    {a : ℝ} (ha : 0 < a) (hr : a ≤ ρ.re) : ‖ρ‖⁻¹ ≤ blendError a w b := by
  rw [← norm_inv, ← blend_residual_moment hb hbal (ha.trans_le hr) hz]
  apply norm_integral_le_of_norm_le (blendError_integrable hb hbal ha)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  have ht' : 1 < (t : ℝ) := ht
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (by linarith), sub_re, neg_re, one_re]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le ht'.le (by linarith)) (norm_nonneg _)

/-- 逼近只需对每个严格大于 1/2 的指数分别成立。 -/
theorem rh_of_blend_approximation
    (h : ∀ a : ℝ, 1 / 2 < a → a < 1 → ∀ ε : ℝ, 0 < ε →
      ∃ (n : ℕ) (w : Fin n → ℂ) (b : Fin n → ℝ),
        (∀ i, 0 < b i ∧ b i ≤ 1) ∧ (∑ i, w i * (b i : ℂ)) = 0 ∧ blendError a w b < ε) :
    RiemannHypothesis := by
  have hu (ρ : ℂ) (hz : riemannZeta ρ = 0) : ρ.re ≤ 1 / 2 := by
    by_contra! hr
    have hl : ρ.re < 1 := lt_of_not_ge (fun ht => riemannZeta_ne_zero_of_one_le_re ht hz)
    have hn : ρ ≠ 0 := by rintro rfl; norm_num at hr
    obtain ⟨n,w,b,hb,hbal,he⟩ := h ρ.re hr hl ‖ρ‖⁻¹ (by positivity)
    exact not_lt_of_ge (blendError_lower_of_zero hb hbal hz (by linarith : 0 < ρ.re) le_rfl) he
  intro s hz hn hs
  have hl := hu _ (reflected_zero hz hn hs)
  rw [sub_re, one_re] at hl
  exact le_antisymm (hu _ hz) (by linarith)

end FormalDerivativeRiemann.ClassicalZeta
