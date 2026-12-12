import FormalDerivativeSzpiro.MarkedSecond

/-! A quadratic competitor fixes every mark but saves nothing. The
calculation includes denominator places and all archimedean errors. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero

variable {K : Type*} [Field K]

variable [NumberField K]

theorem quadratic_chord (P : Place K) {t : K} (ht : t ≠ 0) (hs : t+1 ≠ 0) :
    boundaryOrder P t = chordOrder P t (-(t^2)) := by
  have hneg : ord P (-(t^2)) = 2 * ord P t := by
    have h : ord P (-(t^2)) = ord P (t^2) := by rw [ord, ord, Valuation.map_neg]
    rw [h, ord_pow P ht]
    norm_num
  unfold boundaryOrder chordOrder denOrder
  rw [hneg, show t - -(t^2) = t*(t+1) by ring, ord_mul P ht hs]
  omega

theorem quadratic_keeps {t : K} (ht : t ≠ 0) (hs : t+1 ≠ 0) :
    keepsLayers t (-(t^2)) := by
  intro P
  rw [quadratic_chord P ht hs, sub_self]
  split <;> simp

theorem quadratic_cost {t : K} (ht : t ≠ 0) (hs : t+1 ≠ 0) :
    logHeight (affine (-(t^2))) + archLoss t (-(t^2)) = 2 * logHeight (affine t) := by
  have hu := neg_ne_zero.mpr (pow_ne_zero 2 ht)
  have hne : t ≠ -(t^2) := by
    apply sub_ne_zero.mp
    rw [show t - -(t^2) = t*(t+1) by ring]
    exact mul_ne_zero ht hs
  have hv (P : Place K) : lostLog t (-(t^2)) (FinitePlace.mk P).val = 0 := by
    rw [lost_order P ht hs hu hne, quadratic_chord P ht hs, sub_self, Int.cast_zero, zero_mul]
  have h := sum_lost ht hs hu hne
  unfold placeSum at h
  simp only [hv, finsum_zero, add_zero] at h
  unfold archLoss
  linarith only [h]

/-- A strict height gap already defeats this fixed map for an arbitrary
additive constant. This argument does not assume a failed switch bound. -/
theorem quadratic_too_large {t : K} (ht : t ≠ 0) (hs : t+1 ≠ 0) {δ B : ℝ}
    (h : B < (1-δ) * logHeight (affine t)) :
    (1+δ) * logHeight (affine t) + B <
      logHeight (affine (-(t^2))) + archLoss t (-(t^2)) := by
  rw [quadratic_cost ht hs]
  linarith only [h]

end FormalDerivative.Szpiro.FieldProfile.Line
