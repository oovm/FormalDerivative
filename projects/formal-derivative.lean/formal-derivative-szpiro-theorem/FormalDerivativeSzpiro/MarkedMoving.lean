import FormalDerivativeSzpiro.MarkedQuadratic

/-! The coefficient of a moving second point is charged at its zeros
as well as at its poles. At a denominator place there is a resonance
condition before any saving is possible. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero

variable {K : Type*} [Field K]

variable [NumberField K]

theorem move_order (P : Place K) {t u c : K} (ht : t ≠ 0) (hs : t+1 ≠ 0)
    (hc : c ≠ 0) (he : t - u = c * t * (t+1)) :
    boundaryOrder P t - chordOrder P t u = 2 * denOrder P t - denOrder P u - ord P c := by
  unfold boundaryOrder chordOrder
  rw [he, ord_mul P (mul_ne_zero hc ht) hs, ord_mul P hc ht]
  omega

private theorem strict_sub_order (P : Place K) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : ord P y < ord P x) : ord P (x-y) = ord P y := by
  have hv : P.valuation K x < P.valuation K y := by
    rw [ord_spec P hx, ord_spec P hy, WithZero.exp_lt_exp]
    omega
  rw [ord, (P.valuation K).map_sub_eq_of_lt_right hv]
  rfl

theorem pole_resonance (P : Place K) {t u c : K} (ht : t ≠ 0) (hs : t+1 ≠ 0)
    (hc : c ≠ 0) (he : t - u = c * t * (t+1)) (hp : ord P t < 0)
    (hgain : 0 < boundaryOrder P t - chordOrder P t u) :
    ord P c = -ord P t := by
  rw [move_order P ht hs hc he] at hgain
  unfold denOrder at hgain
  have hv : P.valuation K 1 < P.valuation K t := by
    rw [map_one, ord_spec P ht, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    omega
  have ht1 : ord P (t+1) = ord P t := by
    rw [ord, (P.valuation K).map_add_eq_of_lt_left hv]
    rfl
  have hd : t-u ≠ 0 := he.symm ▸ mul_ne_zero (mul_ne_zero hc ht) hs
  have ho : ord P (t-u) = ord P c + 2 * ord P t := by
    rw [he, ord_mul P (mul_ne_zero hc ht) hs, ord_mul P hc ht, ht1]
    omega
  rcases lt_trichotomy (ord P c) (-ord P t) with h|h|h
  · have ha := strict_sub_order P ht hd (by omega)
    rw [sub_sub_cancel] at ha
    omega
  · exact h
  · have ha := strict_sub_order P hd ht (by omega)
    rw [sub_right_comm, sub_self, zero_sub] at ha
    have hn : ord P (-u) = ord P u := by rw [ord, ord, Valuation.map_neg]
    omega

theorem moving_loss_le (P : Place K) {t u c : K} (ht : t ≠ 0) (hs : t+1 ≠ 0)
    (hc : c ≠ 0) (he : t - u = c * t * (t+1)) :
    boundaryOrder P t - chordOrder P t u ≤ max 0 (-ord P c) + max 0 (ord P c) := by
  by_cases h : 0 < boundaryOrder P t - chordOrder P t u
  · have hp := fun hneg => pole_resonance P ht hs hc he hneg h
    rw [move_order P ht hs hc he]
    unfold denOrder
    by_cases hn : ord P t < 0
    · have := hp hn
      omega
    · omega
  · omega

end FormalDerivative.Szpiro.FieldProfile.Line
