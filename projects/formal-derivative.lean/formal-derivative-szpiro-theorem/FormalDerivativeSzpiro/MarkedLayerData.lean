import FormalDerivativeSzpiro.MarkedCRT

/-! Choose the reciprocal coefficient of the moving point. At poles
we prescribe a first-order change from t+1, not just its order. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero

variable {K : Type*} [Field K]

variable [NumberField K]

def unitPair (P : Place K) (t : K) : Prop :=
  P.valuation K t = 1 ∧ P.valuation K (t+1) = 1

def layerData (P : Place K) (t a : K) : Prop :=
  (unitPair P t → P.valuation K a ≤ 1) ∧
  (¬ unitPair P t → P.valuation K t ≤ 1 → P.valuation K a = WithZero.exp (-1 : ℤ)) ∧
  (1 < P.valuation K t → ord P a = ord P t ∧ ord P (a-(t+1)) = 1 + ord P t)

private theorem choose_slope (t : K) (T : Finset (Place K)) :
    ∃ r : K, (∀ P : Place K, P.valuation K r ≤ 1) ∧ ∀ P ∈ T,
      (P.valuation K t ≤ 1 → P.valuation K r ≤ WithZero.exp (-2 : ℤ)) ∧
      (1 < P.valuation K t → P.valuation K (r-1) = WithZero.exp (-1 : ℤ)) := by
  choose y hy using fun P : Place K => P.valuation_exists_uniformizer' K
  obtain ⟨r, _, hi, hr⟩ := crt_square_avoid T
    (fun P => if P.valuation K t ≤ 1 then 0 else y P + 1) Set.finite_empty
  refine ⟨r, hi, fun P hp => ?_⟩
  have h := hr P hp
  constructor
  · intro hl
    simpa only [ite_eq_left hl, map_zero, sub_zero] using h
  · intro hl
    rw [ite_eq_right (not_le.mpr hl), map_add, map_one,
      ← sub_sub, sub_right_comm] at h
    have hh : WithZero.exp (-2 : ℤ) < P.valuation K (algebraMap (𝓞 K) K (y P)) := by
      rw [hy P, WithZero.exp_lt_exp]
      decide
    exact ((P.valuation K).map_eq_of_sub_lt (h.trans_lt hh)).trans (hy P)

private theorem pole_data (P : Place K) {t r b : K} (ht : t ≠ 0)
    (hp : 1 < P.valuation K t) (hr : P.valuation K (r-1) = WithZero.exp (-1 : ℤ))
    (hb : P.valuation K b = WithZero.exp (-1 : ℤ)) :
    ord P (r*(t+1)+b) = ord P t ∧ ord P (r*(t+1)+b-(t+1)) = 1 + ord P t := by
  let V := P.valuation K
  have hs : V (t+1) = V t := V.map_add_eq_of_lt_left (by rw [map_one]; exact hp)
  have hsmall : WithZero.exp (-1 : ℤ) < 1 := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    decide
  have hr1 : V r = 1 := by
    have h : V (r-1) < V 1 := by rw [map_one]; exact hr.trans_lt hsmall
    exact (V.map_eq_of_sub_lt h).trans (map_one V)
  have hbig : V b < V (r*(t+1)) := by
    rw [map_mul, hr1, one_mul, hs]
    exact hb.trans_lt (hsmall.trans hp)
  have hd : V b < V ((r-1)*(t+1)) := by
    rw [map_mul, hs, show V (r-1) = _ from hr, show V b = _ from hb]
    exact (mul_one _).symm.trans_lt
      (mul_lt_mul_of_pos_left hp (zero_lt_iff.mpr WithZero.exp_ne_zero))
  have ha : V (r*(t+1)+b) = V t := by
    rw [V.map_add_eq_of_lt_left hbig, map_mul, hr1, one_mul, hs]
  have he : V (r*(t+1)+b-(t+1)) = WithZero.exp (-1 : ℤ) * V t := by
    rw [show r*(t+1)+b-(t+1) = (r-1)*(t+1)+b by ring,
      V.map_add_eq_of_lt_left hd, map_mul, hs, show V (r-1) = _ from hr]
  change -WithZero.log (V _) = _ ∧ -WithZero.log (V _) = _
  rw [ha, he, show V t = _ from ord_spec P ht, ← WithZero.exp_add,
    WithZero.log_exp, WithZero.log_exp]
  constructor <;> omega

theorem exists_layer_data {t : K} (ht : t ≠ 0) (hs : t+1 ≠ 0) :
    ∃ a : K, a ≠ 0 ∧ a ≠ t+1 ∧ ∀ P, layerData P t a := by
  let T := ((finite_nonunit ht).union (finite_nonunit hs)).toFinset
  have mem (P : Place K) (h : ¬ unitPair P t) : P ∈ T := by
    simp only [T, Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq]
    exact not_and_or.mp h
  obtain ⟨r, hi, hr⟩ := choose_slope t T
  obtain ⟨b, hb, hj, hk⟩ := crt_simple_avoid T
    (show ({- (r*(t+1)), t+1-r*(t+1)} : Set K).Finite by simp)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hb
  refine ⟨r*(t+1)+b, ?_, ?_, fun P => ?_⟩
  · exact fun h => hb.1 (eq_neg_of_add_eq_zero_left (by rwa [add_comm]))
  · exact fun h => hb.2 (eq_sub_of_add_eq (by rwa [add_comm]))
  refine ⟨fun h => ?_, fun h hl => ?_, fun hp => ?_⟩
  · apply (P.valuation K).map_add_le _ (hj P)
    rw [map_mul, h.2, mul_one]
    exact hi P
  · have hm := mem P h
    have hu : P.valuation K (t+1) ≤ 1 :=
      (P.valuation K).map_add_le hl (map_one _).le
    have hsmall : P.valuation K (r*(t+1)) < P.valuation K b := by
      rw [map_mul, hk P hm]
      exact (mul_le_of_le_one_right zero_le hu).trans_lt
        (((hr P hm).1 hl).trans_lt (WithZero.exp_lt_exp.mpr (by decide)))
    exact ((P.valuation K).map_add_eq_of_lt_right hsmall).trans (hk P hm)
  · have hm := mem P (fun h => hp.ne h.1.symm)
    exact pole_data P ht hp ((hr P hm).2 hp) (hk P hm)

end FormalDerivative.Szpiro.FieldProfile.Line
