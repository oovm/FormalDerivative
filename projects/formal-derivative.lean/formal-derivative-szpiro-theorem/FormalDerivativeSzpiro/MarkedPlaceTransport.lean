import FormalDerivativeSzpiro.MarkedSecond
import FormalDerivativeElementary.FinitePlaceTransport

/-! Compare a marked point and its image under one automorphism.
At finite places the denominator costs permute exactly, leaving only
the change at infinity in the global determinant identity. -/

namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height FormalDerivativeElementary
open scoped Classical WithZero
set_option autoImplicit false

variable {K : Type*} [Field K] [NumberField K]

theorem transported_order (e : K ≃+* K) (P : Place K) (t : K) :
    ord (transportPlace e P) (e t) = ord P t := by
  rw [ord,ord,transportPlace_valuation]

theorem transported_peak (e : K ≃+* K) (P : Place K) {t : K} (ht : t ≠ 0) :
    peak (e t) (FinitePlace.mk (transportPlace e P)).val = peak t (FinitePlace.mk P).val := by
  rw [peak_order _ ((map_ne_zero_iff e e.injective).mpr ht),peak_order P ht,
    denOrder,transported_order,denOrder,weight,weight,transportPlace_norm]

theorem transported_finite_peak (e : K ≃+* K) {t : K} (ht : t ≠ 0) :
    (∑ᶠ P : Place K, peak (e t) (FinitePlace.mk P).val) =
      ∑ᶠ P : Place K, peak t (FinitePlace.mk P).val :=
  (finsum_eq_of_bijective (transportPlace e) (transportPlace e).bijective
    (fun P => (transported_peak e P ht).symm)).symm

/-- The archimedean correction is signed. No hypothesis that the
automorphism fixes all infinite places is used here. -/
noncomputable def transportArch (e : K ≃+* K) (t : K) : ℝ :=
  ∑ v : InfinitePlace K, (v.mult : ℝ) *
    (lostLog t (e t) v.val + peak (e t) v.val - peak t v.val)

theorem transported_finite_loss (e : K ≃+* K) {t : K}
    (ht : t ≠ 0) (hs : t+1 ≠ 0) (hne : t ≠ e t) :
    logHeight (affine t) = transportArch e t +
      ∑ᶠ P : Place K, lostLog t (e t) (FinitePlace.mk P).val := by
  have hu := (map_ne_zero_iff e e.injective).mpr ht
  have he := sum_lost ht hs hu hne
  have ha := sum_peak ht
  have hb := sum_peak hu
  rw [placeSum,transported_finite_peak e ht] at hb
  rw [placeSum] at ha he
  simp only [transportArch,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  linarith only [ha,hb,he]

end FormalDerivative.Szpiro.FieldProfile.Line
