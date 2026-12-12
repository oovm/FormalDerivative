import FormalDerivativeSzpiro.MarkedLayerData

/-! The reciprocal coefficient chosen by CRT realizes the one-layer
bound simultaneously, including at any new primes of its numerator. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero

variable {K : Type*} [Field K]

variable [NumberField K]

private theorem local_nonneg (P : Place K) {x : K} (hx : x ≠ 0) :
    0 ≤ ord P x ↔ P.valuation K x ≤ 1 := by
  rw [ord_spec P hx, ← WithZero.exp_zero, WithZero.exp_le_exp]
  omega

private theorem integral_layers (P : Place K) {t u a : K}
    (ht : t ≠ 0) (hs : t+1 ≠ 0) (hu : u ≠ 0) (ha : a ≠ 0) (hne : t ≠ u)
    (hd : ord P a + ord P (t-u) = ord P t + ord P (t+1))
    (he : layerData P t a) (hi : P.valuation K t ≤ 1) :
    2 * denOrder P t - denOrder P u + ord P a = if unitPair P t then 0 else 1 := by
  have hl := (local_nonneg P ht).mpr hi
  have hs' := (local_nonneg P hs).mpr
    ((P.valuation K).map_add_le hi (show P.valuation K 1 ≤ 1 from (map_one _).le))
  have hreg : 0 ≤ ord P (t-u) → 0 ≤ ord P u := by
    intro h
    apply (local_nonneg P hu).mpr
    have hv := (P.valuation K).map_sub_le hi ((local_nonneg P (sub_ne_zero.mpr hne)).mp h)
    rwa [sub_sub_cancel] at hv
  unfold denOrder
  split
  next good =>
    have hz : ord P t = 0 := by simp only [ord, good.1, WithZero.log_one, neg_zero]
    have hz' : ord P (t+1) = 0 := by simp only [ord, good.2, WithZero.log_one, neg_zero]
    have h0 := (local_nonneg P ha).mpr (he.1 good)
    by_cases h : 0 ≤ ord P (t-u)
    · have := hreg h
      omega
    · have hv : P.valuation K t < P.valuation K (t-u) :=
        hi.trans_lt (lt_of_not_ge (fun hle => h ((local_nonneg P (sub_ne_zero.mpr hne)).mpr hle)))
      have hx := (P.valuation K).map_sub_eq_of_lt_right hv
      rw [sub_sub_cancel] at hx
      have ho : ord P u = ord P (t-u) := by rw [ord, ord, hx]
      omega
  next bad =>
    have h1 : ord P a = 1 := by rw [ord, he.2.1 bad hi, WithZero.log_exp, neg_neg]
    have hn : 0 < ord P t + ord P (t+1) := by
      by_contra! h
      apply bad
      rw [unitPair, ord_spec P ht, ord_spec P hs,
        show ord P t = 0 by omega, show ord P (t+1) = 0 by omega]
      simp
    have := hreg (by omega)
    omega

theorem exact_layer_order (P : Place K) {t u a : K}
    (ht : t ≠ 0) (hs : t+1 ≠ 0) (hu : u ≠ 0) (ha : a ≠ 0) (ha' : a ≠ t+1)
    (hne : t ≠ u) (he : layerData P t a) (heq : a * (t-u) = t * (t+1)) :
    boundaryOrder P t - chordOrder P t u =
      if P.valuation K (-t) = 1 ∧ P.valuation K (1 - -t) = 1 then 0 else 1 := by
  have hd := congrArg (ord P) heq
  rw [ord_mul P ha (sub_ne_zero.mpr hne), ord_mul P ht hs] at hd
  have hf : boundaryOrder P t - chordOrder P t u =
      2 * denOrder P t - denOrder P u + ord P a := by
    unfold boundaryOrder chordOrder
    omega
  rw [hf, Valuation.map_neg, sub_neg_eq_add, add_comm (1 : K) t]
  rcases le_or_gt (P.valuation K t) 1 with hi|hp
  · have h := integral_layers P ht hs hu ha hne hd he hi
    split
    next good => rwa [ite_eq_left (show unitPair P t from good)] at h
    next bad => rwa [ite_eq_right (show ¬ unitPair P t from bad)] at h
  · rw [ite_eq_right (fun h => hp.ne h.1.symm)]
    obtain ⟨h0, h1⟩ := he.2.2 hp
    have hneg := mt (local_nonneg P ht).mp hp.not_ge
    have hprod : a*u = t*(a-(t+1)) := by linear_combination -heq
    have h := congrArg (ord P) hprod
    rw [ord_mul P ha hu, ord_mul P ht (sub_ne_zero.mpr ha')] at h
    unfold denOrder
    omega

theorem exact_layer_point {t : K} (ht : t ≠ 0) (hs : t+1 ≠ 0) :
    ∃ u : K, u ≠ 0 ∧ t ≠ u ∧ ∀ P : Place K, boundaryOrder P t - chordOrder P t u =
      if P.valuation K (-t) = 1 ∧ P.valuation K (1 - -t) = 1 then 0 else 1 := by
  obtain ⟨a, ha, ha', hd⟩ := exists_layer_data ht hs
  let u := t*(a-(t+1))/a
  have hu : u ≠ 0 := div_ne_zero (mul_ne_zero ht (sub_ne_zero.mpr ha')) ha
  have he : a*(t-u) = t*(t+1) := by unfold u; field_simp; ring
  have hne : t ≠ u := sub_ne_zero.mp (right_ne_zero_of_mul (he.symm ▸ mul_ne_zero ht hs))
  exact ⟨u, hu, hne, fun P => exact_layer_order P ht hs hu ha ha' hne (hd P) he⟩

end FormalDerivative.Szpiro.FieldProfile.Line
