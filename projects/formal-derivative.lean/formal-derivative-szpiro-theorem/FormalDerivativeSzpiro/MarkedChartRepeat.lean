import FormalDerivativeSzpiro.MarkedChartSupport

/-! Separate the first finite layer from repeated poles and the
infinite places of each actual logarithmic chart. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero

variable {K : Type*} [Field K] [NumberField K]

noncomputable def repeatMass (x : K) : ℝ :=
  (∑ v : InfinitePlace K, (v.mult : ℝ) * Real.posLog (v x)) +
    ∑ᶠ P : Place K, ((max 0 (denOrder P x - 1) : ℤ) : ℝ) * weight P

theorem repeat_local (P : Place K) {x : K} (hx : x ≠ 0) :
    Real.posLog (FinitePlace.mk P x) - firstLayer P x =
      ((max 0 (denOrder P x - 1) : ℤ) : ℝ) * weight P := by
  have he : Real.posLog (FinitePlace.mk P x) = (denOrder P x : ℝ) * weight P := by
    rw [Real.posLog,finite_log_eq P hx,denOrder,Int.cast_max,Int.cast_zero,Int.cast_neg,
      max_mul_of_nonneg _ _ (weight_nonneg P),zero_mul]
  rw [he,firstLayer]
  split
  next h =>
    rw [ord_spec P hx,← WithZero.exp_zero,WithZero.exp_lt_exp] at h
    have hd : 1 ≤ denOrder P x := by unfold denOrder; omega
    rw [max_eq_right (by omega : 0 ≤ denOrder P x - 1),Int.cast_sub,Int.cast_one]
    ring
  next h =>
    rw [ord_spec P hx,← WithZero.exp_zero,WithZero.exp_lt_exp] at h
    have hd : denOrder P x = 0 := by unfold denOrder; omega
    rw [hd]
    norm_num

theorem repeat_eq {x : K} (hx : x ≠ 0) :
    repeatMass x = logHeight₁ x - chartRad x := by
  rw [← sum_positive x,placeSum,chartRad,add_sub_assoc,
    ← finsum_sub_distrib (positive_terms hx) (firstLayer_terms hx)]
  unfold repeatMass
  exact congrArg (_ + ·) (finsum_congr fun P => (repeat_local P hx).symm)

theorem chart_height_lower {t : K} (ht : t ≠ 0) (hs : t+1 ≠ 0) (i : Fin 3) :
    logHeight (affine t) - archError K ≤ logHeight₁ (chart t i) := by
  fin_cases i
  · change _ ≤ logHeight₁ (t+1)
    have h := affine_height (neg_ne_zero.mpr hs)
    have e : affine (-(t+1)) = affine t ∘ Equiv.swap (0 : Fin 3) 1 := by
      funext j
      fin_cases j
      · rfl
      · change -(-(t+1)+1) = t
        ring
      · rfl
    rw [e,logHeight_comp_equiv,logHeight₁_neg] at h
    exact sub_le_iff_le_add.mpr h
  · change _ ≤ logHeight₁ t⁻¹
    rw [logHeight₁_inv]
    exact sub_le_iff_le_add.mpr (affine_height ht)
  · have he : chart t 2 = -(rotate t)⁻¹ := by
      change t/(t+1) = -(-(t+1)/t)⁻¹
      rw [inv_div,div_neg,neg_neg]
    change _ ≤ logHeight₁ (chart t 2)
    rw [he,logHeight₁_neg,logHeight₁_inv]
    exact (rotate_pair_height ht hs).1

end FormalDerivative.Szpiro.FieldProfile.Line
