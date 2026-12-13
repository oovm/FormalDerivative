import FormalDerivativeRiemann.DedekindFrobDilationExcess

/-! Bound the arithmetic weights and express all selected sums through one subprobability on logarithmic lifts. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset Polynomial FormalDerivativeElementary

open scoped Classical
attribute [local instance] FormalDerivativeElementary.complexSplitLift
  FormalDerivativeElementary.splittingLiftField

variable {K : Type*} [Field K] [NumberField K]

open scoped NNReal

theorem placeLogWeight_le_log_div {L : Type*} [Field L] [NumberField L]
    (g : L ≃ₐ[ℚ] L) {p : ℕ} (hp : p.Prime) :
    placeLogWeight g p ≤ Real.log p / p := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_le
  have hp' := zero_lt_one.trans_le h
  have hm : placePrimeMass L g p ≤ 1 := by
    unfold placePrimeMass
    rw [dite_eq_left hp]
    exact (rationalPlaceMass_mem p g).2
  have hl := Real.log_nonneg h
  unfold placeLogWeight
  rw [sq, ← div_div]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ hp').mpr
    (mul_le_mul (mul_le_of_le_one_left hl hm) (sub_le_self _ zero_le_one)
      (sub_nonneg.mpr h) hl)) hp'.le

/-- One weight on logarithmic coordinates for all real dilations at this scale. -/
def smoothPrimeBand (ω : ℕ → ℝ) (d q B m : ℕ) (U : Finset ℝ) (w : ℝ) : Prop :=
  ∃ W : ℝ → ℝ, (∀ x, 0 ≤ W x) ∧ (∀ x y, |W x - W y| ≤ |x-y|) ∧
    (∀ x : ℝ, ∀ A : Finset ℤ, ∑ k ∈ A, W (x + k * Real.log q) ≤ 1) ∧
    ∀ s : ℝ, inLogBand U w s →
      Real.log q / d + 2 * ((B:ℝ) / m) <
        ∑ p ∈ logBandPrimes (logPrimeScale B m - Real.log s) (Real.log B / 2),
          ω p * W (Real.log p - logPrimeScale B m + Real.log s)

theorem smoothPrimeBand_of_dilation {P : ℚ[X]} {g : P.Gal} {q B m : ℕ} {v : ℝ≥0}
    {w C : ℝ} (hq : 1 < q) (hB : 2 ≤ B) (hv : 1 ≤ (v:ℝ))
    (h : dilationPlaceExcess P g q B m v w C) :
    ∃ U : Finset ℝ, Real.log m ≤ Fintype.card P.Gal * (U.card:ℝ) ∧
      (U.card:ℝ) ≤ C * Real.log m ∧ spacedStarts U w ∧
      (∀ u ∈ U, 0 ≤ u ∧ u+w ≤ Real.log B) ∧
      smoothPrimeBand (placeLogWeight g) (Fintype.card P.Gal) q B m U w := by
  obtain ⟨U,hl,hu,hsp,hb,hex⟩ := h
  have hq' := Real.log_nonneg (show (1:ℝ) ≤ q by exact_mod_cast hq.le)
  refine ⟨U,hl,hu,hsp,hb,normalWindow v (Real.log q),normalWindow_nonneg v hq',
    normalWindow_move hv _,normalWindow_period v hq',?_⟩
  intro s hs
  have hh := hex s hs
  have hb' : (2:ℝ) ≤ B := by exact_mod_cast hB
  have ha : 2 * ((B:ℝ)/m) ≤ (B:ℝ)^2/m := by
    rw [← mul_div_assoc,sq]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb' (by positivity)) (by positivity)
  simp only [placeWindowExcess,movingPlaceTerm,sub_sub_eq_add_sub] at hh
  simp only [sub_add_eq_add_sub]
  linarith only [hh,ha]

end FormalDerivativeRiemann.Dedekind
