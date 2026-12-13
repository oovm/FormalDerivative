import FormalDerivativeSzpiro.MarkedInverseOrbit

/-! On an inverse pair both compensations can be of height size,
but neither alone can pay a cost twice the height. -/

namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero
set_option autoImplicit false

variable {K : Type*} [Field K] [NumberField K]

theorem joint_trace_chart {t : K} (ht : t ≠ 0) (hs : t+1 ≠ 0) :
    joint (-t) = traceSupport t + chartRad (chart t 2) := by
  have h0 : chartRad (t+1) = chartRad t := by
    refine finsum_congr fun P => ?_
    let v := P.valuation K
    have he : 1 < v (t+1) ↔ 1 < v t := by
      constructor
      · intro h
        exact lt_of_not_ge fun he => h.not_ge (v.map_add_le he (map_one _).le)
      · intro h
        rwa [v.map_add_eq_of_lt_left (by rwa [map_one] : v 1 < v t)]
    change (if 1 < v (t+1) then weight P else 0) = if 1 < v t then weight P else 0
    simp only [he]
  rw [← chartRad_sum ht hs,Fin.sum_univ_three,traceSupport]
  change chartRad (t+1) + chartRad t⁻¹ + _ = _
  rw [h0]

theorem third_support_le_height {t : K} (ht : t ≠ 0) (hs : t+1 ≠ 0) :
    joint (-t) - traceSupport t ≤ logHeight (affine t) := by
  have h := repeat_nonneg (chart t 2)
  rw [repeat_eq (regular ht hs 2).1] at h
  rw [joint_trace_chart ht hs]
  linarith only [h,chart_height_upper t 2]

theorem inverse_credit_bound [IsCMField K] {t : K}
    (ht : t ≠ 0) (hs : t+1 ≠ 0) (hne : t ≠ IsCMField.complexConj K t)
    (hi : IsCMField.complexConj K t = t⁻¹) :
    let u := IsCMField.complexConj K t
    max (joint (-t) - movingSupport t u) (extraContact t u) ≤
      logHeight₁ t + archError K := by
  have hh : logHeight₁ t ≤ logHeight (affine t) := by
    have h := chart_height_upper t 1
    change logHeight₁ t⁻¹ ≤ _ at h
    rwa [logHeight₁_inv] at h
  have ha := cm_moving_bound ht hs hne
  dsimp only at ha ⊢
  rw [hi] at ha ⊢
  refine max_le ?_ ?_
  · rw [movingSupport_inv ht hs]
    exact (third_support_le_height ht hs).trans (affine_height ht)
  · linarith only [inverse_drop_mass ht hs (cm_inverse_arch ht hi),ha,hh]

end FormalDerivative.Szpiro.FieldProfile.Line
