import FormalDerivativeSzpiro.MarkedFermatDepth

/-! Read each original chart through the same local period used for new
prime contacts. Only a pole of that chart activates the period test. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height Finset
open scoped Classical WithZero
set_option maxHeartbeats 1200000

variable {K : Type*} [Field K] [NumberField K]

theorem fermat_depth_at_pole (P : Place K) {y : K} (hy : y ≠ 0)
    (ht : 1 < P.valuation K y) :
    fermatDepth P (1-y⁻¹) = -ord P y := by
  have hp := zero_lt_iff.mpr ((P.valuation K).ne_zero_iff.mpr hy)
  have hi : 0 < ord P y⁻¹ := by
    rw [depth_pos_iff P (inv_ne_zero hy),map_inv₀,inv_lt_one₀ hp]
    exact ht
  exact (fermat_depth_at_zero P (inv_ne_zero hy) hi).trans (trace_inverse_order P hy)

noncomputable def poleFermatFee (P : Place K) (y : K) : ℝ :=
  if 1 < P.valuation K y then
    ((max 0 (fermatDepth P (1-y⁻¹) - 1) : ℤ) : ℝ) * weight P else 0

theorem poleFermatFee_eq (P : Place K) {y : K} (hy : y ≠ 0) :
    poleFermatFee P y = ((max 0 (denOrder P y - 1) : ℤ) : ℝ) * weight P := by
  unfold poleFermatFee denOrder
  split
  next h =>
    rw [fermat_depth_at_pole P hy h]
    rw [ord_spec P hy,← WithZero.exp_zero,WithZero.exp_lt_exp] at h
    rw [max_eq_right (by omega : 0 ≤ -ord P y)]
  next h =>
    rw [ord_spec P hy,← WithZero.exp_zero,WithZero.exp_lt_exp] at h
    rw [max_eq_left (by omega : -ord P y ≤ 0)]
    norm_num

noncomputable def poleFermatMass (y : K) : ℝ :=
  (∑ v : InfinitePlace K, (v.mult:ℝ) * Real.posLog (v y)) +
    ∑ᶠ P : Place K, poleFermatFee P y

theorem poleFermatMass_eq {y : K} (hy : y ≠ 0) : poleFermatMass y = repeatMass y := by
  unfold poleFermatMass repeatMass
  exact congrArg (_ + ·) (finsum_congr fun P => poleFermatFee_eq P hy)

theorem switch_of_fermat_chart (δ C : ℝ) (hd : 0 ≤ δ)
    (h : ∀ z : K, z ≠ 0 → z ≠ 1 → ∃ i,
      poleFermatMass (chart (-z) i) ≤ δ * markedHeight z + C) :
    SwitchBound K δ := by
  apply switch_of_one_chart δ C hd
  intro z hz h1
  obtain ⟨i,hi⟩ := h z hz h1
  have hs : -z+1 ≠ 0 := by rw [add_comm,← sub_eq_add_neg]; exact sub_ne_zero.mpr h1.symm
  rw [poleFermatMass_eq (regular (neg_ne_zero.mpr hz) hs i).1] at hi
  exact ⟨i,hi⟩

end FormalDerivative.Szpiro.FieldProfile.Line
