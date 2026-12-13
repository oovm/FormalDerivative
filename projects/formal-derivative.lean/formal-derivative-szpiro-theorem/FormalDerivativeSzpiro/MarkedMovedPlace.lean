import FormalDerivativeSzpiro.MarkedConjugateBudget
import FormalDerivativeSzpiro.MarkedSquareEquivalence

/-! A bad point has to change at least two layers at a single moved
prime, unless the infinite places alone account for the deficit. Fixed
primes and matching deep layers do not contribute to this obstruction. -/

namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height FormalDerivativeElementary
open scoped Classical WithZero
set_option autoImplicit false

variable {K : Type*} [Field K] [NumberField K]

theorem support_of_one_layer_transport (e : K ≃+* K) {t : K}
    (ht : t ≠ 0) (hs : t+1 ≠ 0) (hne : t ≠ e t)
    (h : ∀ P : Place K, transportPlace e P ≠ P → markDrop P t (e t) ≤ 1) :
    logHeight (affine t) + extraContact t (e t) ≤ joint (-t) + transportArch e t := by
  have hz : movingRepeat t (e t) = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun P => ?_
    have hp : markDrop P t (e t) ≤ 1 := by
      by_cases hf : transportPlace e P = P
      · rw [markDrop_eq_zero_at_fixed_place e P hf]
        norm_num
      exact h P hf
    rw [dropTail,max_eq_left (by omega : markDrop P t (e t) - 1 ≤ 0)]
    simp
  rw [transport_budget e ht hs hne,hz,add_zero,add_comm (transportArch e t)]
  exact add_le_add_left (movingSupport_le_joint ht hs _) _

theorem cm_support_of_one_layer [IsCMField K] {z : K}
    (hz : z ≠ 0) (h1 : z ≠ 1) (hne : z ≠ IsCMField.complexConj K z)
    (h : ∀ P : Place K, transportPlace (IsCMField.complexConj K).toRingEquiv P ≠ P →
      markDrop P (-z) (-(IsCMField.complexConj K z)) ≤ 1) :
    logHeight₁ z + extraContact (-z) (-(IsCMField.complexConj K z)) ≤ joint z + archError K := by
  let e := (IsCMField.complexConj K).toRingEquiv
  have ht := neg_ne_zero.mpr hz
  have hs : -z+1 ≠ 0 := by rw [add_comm,← sub_eq_add_neg]; exact sub_ne_zero.mpr h1.symm
  have hg : -z ≠ e (-z) := by rw [map_neg]; exact fun h => hne (neg_injective h)
  have ha := transportArch_le_of_isometry e (IsCMField.infinitePlace_complexConj K) ht hs hg
  have hh := support_of_one_layer_transport e ht hs hg (by rw [map_neg]; exact h)
  have hl := chart_height_upper (-z) 1
  change logHeight₁ (-z)⁻¹ ≤ _ at hl
  rw [logHeight₁_inv,logHeight₁_neg] at hl
  rw [neg_neg] at hh
  have he : e (-z) = -(IsCMField.complexConj K z) := map_neg e _
  rw [← he]
  linarith only [hh,ha,hl]

theorem cm_bad_moved_place [IsCMField K] {z : K}
    (hz : z ≠ 0) (h1 : z ≠ 1) (hne : z ≠ IsCMField.complexConj K z)
    (hbad : joint z + archError K < logHeight₁ z) :
    ∃ P : Place K, transportPlace (IsCMField.complexConj K).toRingEquiv P ≠ P ∧
      2 ≤ markDrop P (-z) (-(IsCMField.complexConj K z)) := by
  by_contra! h
  have hh := cm_support_of_one_layer hz h1 hne (fun P hp => by have := h P hp; omega)
  exact hbad.not_ge ((le_add_of_nonneg_right (extraContact_nonneg _ _)).trans hh)

theorem drop_on_orbit (e : K ≃+* K) (P : Place K) (t : K) :
    let Q := transportPlace e P
    markDrop Q t (e t) = max 0 (max (denOrder Q t - denOrder P t)
      (max (max 0 (ord Q t) - max 0 (ord P t))
        (max 0 (ord Q (t+1)) - max 0 (ord P (t+1))))) := by
  dsimp only [markDrop,denOrder]
  rw [show e t + 1 = e (t+1) by simp,transported_order,transported_order]

end FormalDerivative.Szpiro.FieldProfile.Line
