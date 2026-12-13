import FormalDerivativeSzpiro.MarkedDropMass
import FormalDerivativeSzpiro.MarkedConjugateChord

/-! The finite drop on the moving primes pays the height, including
the extra contact of the two points away from the three marks. -/

namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height FormalDerivativeElementary
open scoped Classical WithZero
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K : Type*} [Field K] [NumberField K]

noncomputable def movingSupport (t u : K) : ℝ := ∑ᶠ P, dropHead t u P
noncomputable def movingRepeat (t u : K) : ℝ := ∑ᶠ P, dropTail t u P
noncomputable def extraContact (t u : K) : ℝ := ∑ᶠ P, diagonalGain t u P

theorem movingSupport_le_joint {t : K} (ht : t ≠ 0) (hs : t+1 ≠ 0) (u : K) :
    movingSupport t u ≤ joint (-t) :=
  finsum_le_finsum (dropHead_terms ht hs u) (joint_terms ht hs) fun P => dropHead_le_fee P t u

theorem extraContact_nonneg (t u : K) : 0 ≤ extraContact t u :=
  finsum_nonneg fun _ => le_max_left _ _

theorem transport_budget (e : K ≃+* K) {t : K}
    (ht : t ≠ 0) (hs : t+1 ≠ 0) (hne : t ≠ e t) :
    logHeight (affine t) + extraContact t (e t) =
      transportArch e t + movingSupport t (e t) + movingRepeat t (e t) := by
  have hu := (map_ne_zero_iff e e.injective).mpr ht
  have hv : e t + 1 ≠ 0 := by simpa only [map_add,map_one] using
    (map_ne_zero_iff e e.injective).mpr hs
  have hl : finiteTerms (lostLog t (e t)) := (boundary_terms ht hs).sub (chord_terms ht hu hne)
  rw [transported_finite_loss e ht hs hne,extraContact,movingSupport,movingRepeat,
    add_assoc,add_assoc,← finsum_add_distrib hl (diagonalGain_terms ht hs hu hne),
    ← finsum_add_distrib (dropHead_terms ht hs _) (dropTail_terms ht hs _)]
  exact congrArg (_ + ·) (finsum_congr fun P => drop_decomposition P ht hs hu hv hne)

theorem cm_moving_bound [IsCMField K] {t : K}
    (ht : t ≠ 0) (hs : t+1 ≠ 0) (hne : t ≠ IsCMField.complexConj K t) :
    let u := IsCMField.complexConj K t
    logHeight (affine t) + extraContact t u ≤ archError K + movingSupport t u + movingRepeat t u := by
  exact (transport_budget (IsCMField.complexConj K).toRingEquiv ht hs hne).trans_le
    (add_le_add_left (add_le_add_left (cm_transportArch_le ht hs hne) _) _)

/-- A failed three-point estimate forces repeated layers at moved
places, even after paying for the full stationary part of the radical. -/
theorem cm_bad_moving_repeat [IsCMField K] {t : K} {δ B : ℝ}
    (ht : t ≠ 0) (hs : t+1 ≠ 0) (hne : t ≠ IsCMField.complexConj K t)
    (hbad : joint (-t) + B < (1-δ) * logHeight (affine t)) :
    let u := IsCMField.complexConj K t
    δ * logHeight (affine t) + B + (joint (-t) - movingSupport t u) +
      extraContact t u < archError K + movingRepeat t u := by
  have h := cm_moving_bound ht hs hne
  dsimp only at h ⊢
  linarith only [h,hbad]

end FormalDerivative.Szpiro.FieldProfile.Line
