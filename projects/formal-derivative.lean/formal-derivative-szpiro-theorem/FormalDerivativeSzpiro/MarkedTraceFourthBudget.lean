import FormalDerivativeSzpiro.MarkedTraceFourthLocal

/-! Independent of the size of x, the fourth-power radical differs by at most the support of two. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero
set_option maxHeartbeats 1000000

variable {K : Type*} [Field K] [NumberField K]

theorem trace_layer_pair (P : Place K) {a : K} (ha : a ≠ 0) :
    firstLayer P a + firstLayer P a⁻¹ = if P.valuation K a = 1 then 0 else weight P := by
  have hv := zero_lt_iff.mpr ((P.valuation K).ne_zero_iff.mpr ha)
  unfold firstLayer
  simp only [map_inv₀,one_lt_inv₀ hv]
  rcases lt_trichotomy (P.valuation K a) 1 with h|h|h
  · simp [h,h.ne,h.not_gt]
  · simp [h]
  · simp [h,h.ne',h.not_gt]

theorem trace_fourth_fee (P : Place K) {x : K} (hx : x ≠ 0) (hn : x^2-1 ≠ 0)
    (hp : x^2+1 ≠ 0) :
    let a := x * traceTransform x
    let A := firstLayer P a + firstLayer P a⁻¹
    A ≤ markedFee P (x^4) ∧ markedFee P (x^4) ≤ A + firstLayer P (2:K)⁻¹ := by
  have hw : traceTransform x ≠ 0 := div_ne_zero hn hp
  have hpos := weight_nonneg P
  have h2 : 0 ≤ firstLayer P (2:K)⁻¹ := by
    unfold firstLayer
    split <;> first | exact hpos | exact le_rfl
  dsimp only
  rw [trace_layer_pair P (mul_ne_zero hx hw),map_mul]
  unfold markedFee
  rw [map_pow]
  by_cases hu : P.valuation K x = 1
  · simp only [hu,one_pow,one_mul,true_and]
    obtain ⟨hm,hc⟩ := trace_fourth_unit P hp hu
    by_cases he : P.valuation K (1-x^4) = 1
    · simp [he,hm he,h2]
    rw [ite_eq_right he]
    by_cases ht : P.valuation K (traceTransform x) = 1
    · rw [ite_eq_left ht,show firstLayer P (2:K)⁻¹ = weight P from ite_eq_left (hc ht he)]
      simp [hpos]
    · rw [ite_eq_right ht]
      exact ⟨le_rfl,le_add_of_nonneg_right h2⟩
  · have h4 : (P.valuation K x)^4 ≠ 1 := by
      rcases lt_or_gt_of_ne hu with h|h
      · exact (pow_lt_one₀ zero_le h (by decide : (4:ℕ) ≠ 0)).ne
      · exact (one_lt_pow₀ h (by decide : (4:ℕ) ≠ 0)).ne'
    rw [trace_transform_unit P x hu,mul_one,ite_eq_right hu,ite_eq_right (fun h => h4 h.1)]
    exact ⟨le_rfl,le_add_of_nonneg_right h2⟩

theorem trace_fourth_budget {x : K} (hx : x ≠ 0) (hn : x^2-1 ≠ 0) (hp : x^2+1 ≠ 0) :
    traceSupport (x * traceTransform x) ≤ joint (x^4) ∧
    joint (x^4) ≤ traceSupport (x * traceTransform x) + chartRad (2:K)⁻¹ := by
  have hw : traceTransform x ≠ 0 := div_ne_zero hn hp
  have ha := mul_ne_zero hx hw
  have h4 : x^4 ≠ 1 := sub_ne_zero.mp (by
    rw [show x^4-1 = (x^2-1)*(x^2+1) by ring]
    exact mul_ne_zero hn hp)
  have hj := markedFee_terms (pow_ne_zero 4 hx) h4
  have hf : Function.HasFiniteSupport (fun P : Place K =>
      firstLayer P (x * traceTransform x) + firstLayer P (x * traceTransform x)⁻¹) :=
    (firstLayer_terms ha).add (firstLayer_terms (inv_ne_zero ha))
  have h2 := firstLayer_terms (inv_ne_zero (by norm_num : (2:K) ≠ 0))
  unfold traceSupport chartRad
  rw [← finsum_add_distrib (firstLayer_terms ha) (firstLayer_terms (inv_ne_zero ha)),
    ← finsum_add_distrib hf h2]
  exact ⟨finsum_le_finsum hf hj fun P => (trace_fourth_fee P hx hn hp).1,
    finsum_le_finsum hj (hf.add h2) fun P => (trace_fourth_fee P hx hn hp).2⟩

end FormalDerivative.Szpiro.FieldProfile.Line
