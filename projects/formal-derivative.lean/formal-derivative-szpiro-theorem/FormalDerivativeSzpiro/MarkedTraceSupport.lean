import FormalDerivativeSzpiro.MarkedSquareEquivalence

/-! For a signed trace, the two orientations of a unit parameter account for all poles. This equality includes the primes above two. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero
set_option maxHeartbeats 1000000

variable {K : Type*} [Field K] [NumberField K]

theorem trace_firstLayer (P : Place K) {x e : K} (hx : x ≠ 0) (he : e = 1 ∨ e = -1) :
    firstLayer P x + firstLayer P x⁻¹ = firstLayer P (x + e*x⁻¹) := by
  let v := P.valuation K
  have hp : 0 < v x := zero_lt_iff.mpr (v.ne_zero_iff.mpr hx)
  have hv : v e = 1 := by rcases he with rfl|rfl <;> simp
  have hu : v (e*x⁻¹) = (v x)⁻¹ := by rw [map_mul,hv,one_mul,map_inv₀]
  change (if 1 < v x then weight P else 0) + (if 1 < v x⁻¹ then weight P else 0) =
    if 1 < v (x + e*x⁻¹) then weight P else 0
  rw [map_inv₀]
  rcases lt_trichotomy (v x) 1 with h|h|h
  · have hi := (one_lt_inv₀ hp).mpr h
    have ht := v.map_add_eq_of_lt_right (show v x < v (e*x⁻¹) by rw [hu]; exact h.trans hi)
    simp only [ht,hu,ite_eq_left hi,ite_eq_right h.not_gt,zero_add]
  · have hu' : v (e*x⁻¹) = 1 := by rw [hu,h,inv_one]
    have ht := v.map_add_le h.le hu'.le
    simp [h,ht.not_gt]
  · have hi := (inv_lt_one₀ hp).mpr h
    have ht := v.map_add_eq_of_lt_left (show v (e*x⁻¹) < v x by rw [hu]; exact hi.trans h)
    simp only [ht,ite_eq_left h,ite_eq_right hi.not_gt,add_zero]

theorem trace_radical {x e r : K} (hx : x ≠ 0) (he : e = 1 ∨ e = -1)
    (hr : x + e*x⁻¹ = 2*r) :
    chartRad x + chartRad x⁻¹ = chartRad (2*r) := by
  rw [chartRad,chartRad,chartRad,← finsum_add_distrib (firstLayer_terms hx)
    (firstLayer_terms (inv_ne_zero hx)),← hr]
  exact finsum_congr fun P => trace_firstLayer P hx he

theorem trace_radical_window {r : K} (hr : r ≠ 0) :
    chartRad (2*r) ≤ chartRad r ∧ chartRad r ≤ chartRad (2*r) + chartRad (2:K)⁻¹ := by
  have h2 : (2:K) ≠ 0 := by norm_num
  have ht := firstLayer_terms (mul_ne_zero h2 hr)
  have hu := firstLayer_terms hr
  have hd := firstLayer_terms (inv_ne_zero h2)
  unfold chartRad
  rw [← finsum_add_distrib ht hd]
  constructor
  · refine finsum_le_finsum ht hu fun P => ?_
    let v := P.valuation K
    have h : v 2 ≤ 1 := by
      rw [show (2:K) = 1+1 by norm_num]
      exact v.map_add_le (map_one _).le (map_one _).le
    have hl : v (2*r) ≤ v r := by rw [map_mul]; exact mul_le_of_le_one_left zero_le h
    unfold firstLayer
    split
    next h' => rw [ite_eq_left (h'.trans_le hl)]
    next => split <;> first | exact weight_nonneg P | exact le_rfl
  · refine finsum_le_finsum hu (ht.add hd) fun P => ?_
    let v := P.valuation K
    have hw := weight_nonneg P
    have hn : 0 < v 2 := zero_lt_iff.mpr (v.ne_zero_iff.mpr h2)
    have hh (h : 1 < v r) (h' : ¬1 < v (2*r)) : 1 < v (2:K)⁻¹ := by
      rw [map_inv₀,one_lt_inv₀ hn]
      by_contra! hle
      rw [map_mul] at h'
      exact h' (h.trans_le (le_mul_of_one_le_left zero_le hle))
    unfold firstLayer
    by_cases ha : 1 < v r
    · rw [ite_eq_left ha]
      by_cases hb : 1 < v (2*r)
      · rw [ite_eq_left hb]
        split <;> linarith
      · rw [ite_eq_right hb,ite_eq_left (hh ha hb),zero_add]
    · rw [ite_eq_right ha]
      split_ifs <;> linarith

end FormalDerivative.Szpiro.FieldProfile.Line
