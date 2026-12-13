import FormalDerivativeSzpiro.MarkedConjugateBudget
import FormalDerivativeSzpiro.MarkedTraceFreshCost

/-! For inverse pairs the moving divisor consists of every zero and
pole. Contact with the third mark, however deep, is shared exactly. -/

namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K : Type*} [Field K] [NumberField K]

theorem markDrop_inv (P : Place K) {t : K} (ht : t ≠ 0) (hs : t+1 ≠ 0) :
    markDrop P t t⁻¹ = |ord P t| := by
  have he : ord P (t⁻¹+1) = ord P (t+1) - ord P t := by
    rw [show t⁻¹+1 = (t+1)*t⁻¹ by field_simp; ring,
      ord_mul P hs (inv_ne_zero ht),trace_inverse_order P ht,sub_eq_add_neg]
  unfold markDrop denOrder
  rw [he,trace_inverse_order P ht,abs_eq_max_neg]
  omega

theorem movingSupport_inv {t : K} (ht : t ≠ 0) (hs : t+1 ≠ 0) :
    movingSupport t t⁻¹ = traceSupport t := by
  rw [movingSupport,traceSupport,chartRad,chartRad,
    ← finsum_add_distrib (firstLayer_terms ht) (firstLayer_terms (inv_ne_zero ht))]
  refine finsum_congr fun P => ?_
  rw [dropHead,markDrop_inv P ht hs,firstLayer,firstLayer,ord_spec P ht,
    ord_spec P (inv_ne_zero ht),trace_inverse_order P ht,← WithZero.exp_zero]
  simp [WithZero.exp_lt_exp,abs_eq_max_neg]
  split_ifs <;> first | omega | simp

private theorem positive_at_unit_arch {t : K}
    (h : ∀ v : InfinitePlace K, v t = 1) :
    (∑ᶠ P : Place K, Real.posLog (FinitePlace.mk P t)) = logHeight₁ t := by
  rw [← sum_positive t,placeSum]
  have ha : ∀ v : InfinitePlace K, v.val t = 1 := h
  simp only [ha,Real.posLog_one,mul_zero,Finset.sum_const_zero,zero_add]
  rfl

theorem inverse_drop_mass {t : K} (ht : t ≠ 0) (hs : t+1 ≠ 0)
    (h : ∀ v : InfinitePlace K, v t = 1) :
    movingSupport t t⁻¹ + movingRepeat t t⁻¹ = 2 * logHeight₁ t := by
  have hi : ∀ v : InfinitePlace K, v t⁻¹ = 1 := fun v => by rw [map_inv₀,h,inv_one]
  rw [movingSupport,movingRepeat,← finsum_add_distrib (dropHead_terms ht hs _)
    (dropTail_terms ht hs _),two_mul]
  have hr : logHeight₁ t + logHeight₁ t =
      ∑ᶠ P : Place K, (Real.posLog (FinitePlace.mk P t) + Real.posLog (FinitePlace.mk P t⁻¹)) := by
    have fa : Function.HasFiniteSupport (fun P : Place K => Real.posLog (FinitePlace.mk P t)) :=
      positive_terms ht
    have fb : Function.HasFiniteSupport (fun P : Place K => Real.posLog (FinitePlace.mk P t⁻¹)) :=
      positive_terms (inv_ne_zero ht)
    rw [finsum_add_distrib fa fb,
      positive_at_unit_arch h,positive_at_unit_arch hi,logHeight₁_inv]
  rw [hr]
  refine finsum_congr fun P => ?_
  rw [dropHead,dropTail,markDrop_inv P ht hs,Real.posLog,Real.posLog,finite_log_eq P ht,
    finite_log_eq P (inv_ne_zero ht),trace_inverse_order P ht,Int.cast_neg,neg_neg]
  have hz (a : ℝ) : max 0 (a * weight P) = max 0 a * weight P := by
    rw [max_mul_of_nonneg _ _ (weight_nonneg P),zero_mul]
  have ha : max 0 (-(ord P t : ℝ)) + max 0 (ord P t : ℝ) = ((|ord P t| : ℤ) : ℝ) := by
    exact_mod_cast (show max 0 (-ord P t) + max 0 (ord P t) = |ord P t| by rw [abs_eq_max_neg]; omega)
  rw [hz,hz,← add_mul,ha]
  split
  · rw [max_eq_right (by omega : 0 ≤ |ord P t|-1)]
    push_cast
    ring
  · have h : |ord P t| = max (ord P t) (-ord P t) := abs_eq_max_neg
    rw [show ord P t = 0 by omega]
    norm_num

end FormalDerivative.Szpiro.FieldProfile.Line
