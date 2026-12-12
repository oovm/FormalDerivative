import FormalDerivativeSzpiro.MarkedMoving

/-! A small moving coefficient cannot provide the required global saving,
even before requiring the repeated layers to be preserved. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero

variable {K : Type*} [Field K]

variable [NumberField K]

theorem moving_log_le (P : Place K) {t u c : K} (ht : t ≠ 0) (hs : t+1 ≠ 0)
    (hu : u ≠ 0) (hne : t ≠ u) (hc : c ≠ 0) (he : t - u = c * t * (t+1)) :
    lostLog t u (FinitePlace.mk P).val ≤
      Real.posLog (FinitePlace.mk P c) + Real.posLog (FinitePlace.mk P c⁻¹) := by
  have h := mul_le_mul_of_nonneg_right
    (Int.cast_le.mpr (moving_loss_le P ht hs hc he) :
      ((boundaryOrder P t - chordOrder P t u : ℤ) : ℝ) ≤
        ((max 0 (-ord P c) + max 0 (ord P c) : ℤ) : ℝ)) (weight_nonneg P)
  have hi : FinitePlace.mk P c⁻¹ = (FinitePlace.mk P c)⁻¹ :=
    map_inv₀ (FinitePlace.mk P).val c
  rw [lost_order P ht hs hu hne, Real.posLog, Real.posLog, hi, Real.log_inv,
    finite_log_eq P hc, neg_mul, neg_neg]
  simpa only [Int.cast_add, Int.cast_max, Int.cast_neg, Int.cast_zero, add_mul,
    max_mul_of_nonneg _ _ (weight_nonneg P), zero_mul, neg_mul] using h

private theorem finite_positive_le (x : K) :
    (∑ᶠ P : Place K, Real.posLog (FinitePlace.mk P x)) ≤ logHeight₁ x := by
  rw [← sum_positive, placeSum]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg)

theorem moving_height {t u c : K} (ht : t ≠ 0) (hs : t+1 ≠ 0)
    (hu : u ≠ 0) (hne : t ≠ u) (hc : c ≠ 0) (he : t - u = c * t * (t+1)) :
    2 * logHeight (affine t) ≤
      logHeight (affine u) + archLoss t u + 2 * logHeight₁ c := by
  have hf : finiteTerms (lostLog t u) :=
    (boundary_terms ht hs).sub (chord_terms ht hu hne)
  have h := finsum_le_finsum hf ((positive_terms hc).add (positive_terms (inv_ne_zero hc)))
    (fun P => moving_log_le P ht hs hu hne hc he)
  simp only [Pi.add_apply] at h
  rw [finsum_add_distrib (positive_terms hc) (positive_terms (inv_ne_zero hc))] at h
  have hf' := h.trans (add_le_add (finite_positive_le c) (finite_positive_le c⁻¹))
  rw [logHeight₁_inv] at hf'
  have hl := sum_lost ht hs hu hne
  unfold placeSum at hl
  unfold archLoss
  linarith only [hl, hf']

/-- The quotient is defined for every distinct competitor. Its height
must grow linearly in H(t) if the adjusted height has slope below two. -/
theorem coefficient_floor {t u : K} (ht : t ≠ 0) (hs : t+1 ≠ 0)
    (hu : u ≠ 0) (hne : t ≠ u) {δ B : ℝ}
    (h : logHeight (affine u) + archLoss t u ≤ (1+δ) * logHeight (affine t) + B) :
    (1-δ) * logHeight (affine t) - B ≤ 2 * logHeight₁ ((t-u)/(t*(t+1))) := by
  have hc := div_ne_zero (sub_ne_zero.mpr hne) (mul_ne_zero ht hs)
  have he : t-u = (t-u)/(t*(t+1)) * t * (t+1) := by field_simp
  linarith only [moving_height ht hs hu hne hc he, h]

end FormalDerivative.Szpiro.FieldProfile.Line
