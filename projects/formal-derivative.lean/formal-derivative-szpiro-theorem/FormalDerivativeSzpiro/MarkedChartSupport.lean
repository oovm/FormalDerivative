import FormalDerivativeSzpiro.MarkedPrimeControl

/-! The three logarithmic charts have disjoint finite pole supports.
Use the same parameter for the three coordinates throughout. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero
set_option maxHeartbeats 900000

variable {K : Type*} [Field K] [NumberField K]

noncomputable def firstLayer (P : Place K) (x : K) : ℝ :=
  if 1 < P.valuation K x then weight P else 0

theorem firstLayer_terms {x : K} (hx : x ≠ 0) :
    Function.HasFiniteSupport (fun P : Place K => firstLayer P x) := by
  refine (finite_nonunit hx).subset ?_
  intro P hP he
  exact hP (by simp [firstLayer,he])

theorem chart_first_partition (P : Place K) {t : K} (ht : t ≠ 0) (hs : t+1 ≠ 0) :
    ∑ i, firstLayer P (chart t i) =
      if P.valuation K (-t) = 1 ∧ P.valuation K (1 - -t) = 1 then 0 else weight P := by
  let v := P.valuation K
  have ht' : v t ≠ 0 := v.ne_zero_iff.mpr ht
  have hs' : v (t+1) ≠ 0 := v.ne_zero_iff.mpr hs
  rw [Fin.sum_univ_three,Valuation.map_neg,sub_neg_eq_add,add_comm (1:K) t]
  change (if 1 < v (t+1) then weight P else 0) +
    (if 1 < v t⁻¹ then weight P else 0) +
    (if 1 < v (t/(t+1)) then weight P else 0) =
    if v t = 1 ∧ v (t+1) = 1 then 0 else weight P
  simp only [map_inv₀,map_div₀,one_lt_div₀ (zero_lt_iff.mpr hs'),
    one_lt_inv₀ (zero_lt_iff.mpr ht')]
  rcases lt_trichotomy (v t) 1 with h|h|h
  · have e : v (t+1) = 1 := (v.map_add_eq_of_lt_right (by rwa [map_one])).trans (map_one _)
    simp [e,h,h.ne,h.not_gt]
  · have hle := v.map_add_le h.le (show v 1 ≤ 1 from (map_one _).le)
    rcases hle.eq_or_lt with he|he
    · simp [h,he]
    · simp [h,he,he.ne,he.not_gt]
  · have e : v (t+1) = v t := v.map_add_eq_of_lt_left (by rwa [map_one])
    simp [e,h,h.ne',h.not_gt]

noncomputable def chartRad (x : K) : ℝ := ∑ᶠ P : Place K, firstLayer P x

theorem chartRad_nonneg (x : K) : 0 ≤ chartRad x := by
  exact finsum_nonneg fun P => by unfold firstLayer; split <;> simp [weight_nonneg]

theorem chartRad_sum {t : K} (ht : t ≠ 0) (hs : t+1 ≠ 0) :
    ∑ i, chartRad (chart t i) = joint (-t) := by
  have hf (i : Fin 3) := firstLayer_terms (regular ht hs i).1
  have h01 : Function.HasFiniteSupport (fun P : Place K =>
      firstLayer P (chart t 0) + firstLayer P (chart t 1)) := (hf 0).add (hf 1)
  rw [Fin.sum_univ_three,chartRad,chartRad,chartRad,
    ← finsum_add_distrib (hf 0) (hf 1),← finsum_add_distrib h01 (hf 2)]
  exact finsum_congr fun P => by simpa only [Fin.sum_univ_three] using chart_first_partition P ht hs

end FormalDerivative.Szpiro.FieldProfile.Line
