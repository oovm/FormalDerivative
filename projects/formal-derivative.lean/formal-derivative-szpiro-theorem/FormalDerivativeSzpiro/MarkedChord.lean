import FormalDerivativeSzpiro.MarkedContactBudget

/-! The determinant between two distinct points and the contact with
the three marks. Both are computed on the same normalized projective line. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero

variable {K : Type*} [Field K]

noncomputable def boundaryLog (t : K) (v : AbsoluteValue K ℝ) : ℝ :=
  (peak t v + peak t v + peak t v) - (Real.log (v t) + Real.log (v (t+1)))

noncomputable def chordLog (t u : K) (v : AbsoluteValue K ℝ) : ℝ :=
  peak t v + peak u v - Real.log (v (t-u))

/-- Local cost of retaining the contacts of t in a second point u. -/
noncomputable def lostLog (t u : K) (v : AbsoluteValue K ℝ) : ℝ :=
  boundaryLog t v - chordLog t u v

variable [NumberField K]

theorem boundary_terms {t : K} (ht : t ≠ 0) (hs : t+1 ≠ 0) :
    finiteTerms (boundaryLog t) := by
  have h := peak_terms ht
  exact ((h.add h).add h).sub ((principal_terms ht).add (principal_terms hs))

theorem chord_terms {t u : K} (ht : t ≠ 0) (hu : u ≠ 0) (hne : t ≠ u) :
    finiteTerms (chordLog t u) :=
  ((peak_terms ht).add (peak_terms hu)).sub (principal_terms (sub_ne_zero.mpr hne))

theorem sum_boundary {t : K} (ht : t ≠ 0) (hs : t+1 ≠ 0) :
    placeSum (boundaryLog t) = 3 * logHeight (affine t) := by
  have h := peak_terms ht
  have h2 : finiteTerms (fun v => peak t v + peak t v) := h.add h
  have h3 : finiteTerms (fun v => peak t v + peak t v + peak t v) := h2.add h
  have hp : finiteTerms (fun v => Real.log (v t) + Real.log (v (t+1))) :=
    (principal_terms ht).add (principal_terms hs)
  unfold boundaryLog
  rw [sum_sub h3 hp, sum_add h2 h, sum_add h h, sum_add (principal_terms ht) (principal_terms hs),
    sum_peak ht, sum_principal ht, sum_principal hs]
  ring

theorem sum_chord {t u : K} (ht : t ≠ 0) (hu : u ≠ 0) (hne : t ≠ u) :
    placeSum (chordLog t u) = logHeight (affine t) + logHeight (affine u) := by
  have hf : finiteTerms (fun v => peak t v + peak u v) := (peak_terms ht).add (peak_terms hu)
  unfold chordLog
  rw [sum_sub hf (principal_terms (sub_ne_zero.mpr hne)), sum_add (peak_terms ht) (peak_terms hu),
    sum_peak ht, sum_peak hu, sum_principal (sub_ne_zero.mpr hne), sub_zero]

/-- t-u is nonzero, so its finite gains cannot be counted a second time
at infinity. The logarithmic sums are unnormalized throughout. -/
theorem sum_lost {t u : K} (ht : t ≠ 0) (hs : t+1 ≠ 0) (hu : u ≠ 0) (hne : t ≠ u) :
    placeSum (lostLog t u) = 2 * logHeight (affine t) - logHeight (affine u) := by
  unfold lostLog
  rw [sum_sub (boundary_terms ht hs) (chord_terms ht hu hne),
    sum_boundary ht hs, sum_chord ht hu hne]
  ring

noncomputable def denOrder (P : Place K) (t : K) : ℤ := max 0 (-ord P t)

noncomputable def boundaryOrder (P : Place K) (t : K) : ℤ :=
  3 * denOrder P t + ord P t + ord P (t+1)

noncomputable def chordOrder (P : Place K) (t u : K) : ℤ :=
  denOrder P t + denOrder P u + ord P (t-u)

theorem peak_order (P : Place K) {t : K} (ht : t ≠ 0) :
    peak t (FinitePlace.mk P).val = (denOrder P t : ℝ) * weight P := by
  change Real.log (⨆ i, FinitePlace.mk P (affine t i)) = _
  rw [finite_sup, ← Real.posLog_eq_log_max_one
    (show 0 ≤ FinitePlace.mk P t from (FinitePlace.mk P).val.nonneg _),
    Real.posLog, finite_log_eq P ht, denOrder, Int.cast_max, Int.cast_zero, Int.cast_neg,
    max_mul_of_nonneg _ _ (weight_nonneg P), zero_mul]

theorem lost_order (P : Place K) {t u : K} (ht : t ≠ 0) (hs : t+1 ≠ 0)
    (hu : u ≠ 0) (hne : t ≠ u) :
    lostLog t u (FinitePlace.mk P).val =
      ((boundaryOrder P t - chordOrder P t u : ℤ) : ℝ) * weight P := by
  unfold lostLog boundaryLog chordLog
  rw [peak_order P ht, peak_order P hu]
  change (_ - (Real.log (FinitePlace.mk P t) + Real.log (FinitePlace.mk P (t+1)))) -
    (_ - Real.log (FinitePlace.mk P (t-u))) = _
  rw [finite_log_eq P ht, finite_log_eq P hs, finite_log_eq P (sub_ne_zero.mpr hne)]
  unfold boundaryOrder chordOrder
  push_cast
  ring

end FormalDerivative.Szpiro.FieldProfile.Line
