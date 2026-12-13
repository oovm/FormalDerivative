import FormalDerivativeSzpiro.MarkedPlaceTransport

/-! The positive part of the determinant loss is exactly the largest
drop among the three normalized orders. This distinguishes sharing one
layer from matching every repeated layer of a contact. -/

namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height FormalDerivativeElementary
open scoped Classical WithZero
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {K : Type*} [Field K] [NumberField K]

private theorem ord_sub_min (P : Place K) {x y : K}
    (hx : x ≠ 0) (hy : y ≠ 0) (hd : x-y ≠ 0) :
    min (ord P x) (ord P y) ≤ ord P (x-y) := by
  have h := (P.valuation K).map_sub_le
    (le_max_left (P.valuation K x) (P.valuation K y)) (le_max_right _ _)
  rw [ord_spec P hx,ord_spec P hy,ord_spec P hd] at h
  rcases le_total (ord P x) (ord P y) with he|he
  · rw [max_eq_left (WithZero.exp_le_exp.mpr (by omega)),WithZero.exp_le_exp] at h
    omega
  · rw [max_eq_right (WithZero.exp_le_exp.mpr (by omega)),WithZero.exp_le_exp] at h
    omega

private theorem ord_triangle (P : Place K) {x y : K}
    (hx : x ≠ 0) (hy : y ≠ 0) (hne : x ≠ y) :
    min (ord P x) (ord P y) ≤ ord P (x-y) ∧
    min (ord P x) (ord P (x-y)) ≤ ord P y ∧
    min (ord P y) (ord P (x-y)) ≤ ord P x := by
  have ha := ord_sub_min P hx (sub_ne_zero.mpr hne) (by rwa [sub_sub_cancel])
  have hb := ord_sub_min P hy (sub_ne_zero.mpr hne.symm) (by rwa [sub_sub_cancel])
  have he : ord P (y-x) = ord P (x-y) := by rw [ord,ord,(P.valuation K).map_sub_swap]
  rw [sub_sub_cancel] at ha
  rw [sub_sub_cancel,he] at hb
  exact ⟨ord_sub_min P hx hy (sub_ne_zero.mpr hne),ha,hb⟩

private theorem mark_order_shape (P : Place K) {t : K} (ht : t ≠ 0) (hs : t+1 ≠ 0) :
    (ord P t = 0 ∧ 0 ≤ ord P (t+1)) ∨
    (0 ≤ ord P t ∧ ord P (t+1) = 0) ∨
    (ord P t < 0 ∧ ord P (t+1) = ord P t) := by
  have h := ord_triangle P hs ht (show t+1 ≠ t by simp)
  rw [add_sub_cancel_left,show ord P 1 = 0 by simp [ord]] at h
  omega

noncomputable def markDrop (P : Place K) (t u : K) : ℤ :=
  max 0 (max (denOrder P t - denOrder P u)
    (max (max 0 (ord P t) - max 0 (ord P u))
      (max 0 (ord P (t+1)) - max 0 (ord P (u+1)))))

theorem markDrop_eq_loss (P : Place K) {t u : K}
    (ht : t ≠ 0) (hs : t+1 ≠ 0) (hu : u ≠ 0) (hv : u+1 ≠ 0) (hne : t ≠ u) :
    markDrop P t u = max 0 (boundaryOrder P t - chordOrder P t u) := by
  have h := ord_triangle P ht hu hne
  have h' := ord_triangle P hs hv (show t+1 ≠ u+1 by simpa using hne)
  rw [add_sub_add_right_eq_sub] at h'
  unfold markDrop boundaryOrder chordOrder denOrder
  rcases mark_order_shape P ht hs with ha|ha|ha <;>
    rcases mark_order_shape P hu hv with hb|hb|hb <;> omega

theorem markDrop_eq_zero_of_agreement (P : Place K) {t u : K}
    (ha : ord P t = ord P u) (hb : ord P (t+1) = ord P (u+1)) :
    markDrop P t u = 0 := by
  simp [markDrop,denOrder,ha,hb]

theorem markDrop_eq_zero_at_fixed_place (e : K ≃+* K) (P : Place K)
    (hf : transportPlace e P = P) (t : K) : markDrop P t (e t) = 0 := by
  have h (x : K) : ord P x = ord P (e x) := by
    simpa only [hf] using (transported_order e P x).symm
  exact markDrop_eq_zero_of_agreement P (h t) (by simpa using h (t+1))

end FormalDerivative.Szpiro.FieldProfile.Line
