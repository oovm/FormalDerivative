import FormalDerivativeRiemann.DedekindFrobPlaceGrowth
import FormalDerivativeElementary.NormalWindowTilt

/-! The exact unramified place weight admits a uniform inverse-square cutoff majorant. -/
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

variable {L : Type*} [Field L] [NumberField L]

noncomputable def placeLogWeight (g : L ≃ₐ[ℚ] L) (p : ℕ) : ℝ :=
  placePrimeMass L g p * Real.log p * ((p:ℝ)-1)/(p:ℝ)^2

theorem placeLogWeight_mem (g : L ≃ₐ[ℚ] L) (p : ℕ) :
    placeLogWeight g p ∈ Set.Icc (0:ℝ) 1 := by
  by_cases hp : p.Prime
  · let _ : Fact p.Prime := ⟨hp⟩
    have h : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_le
    have hpos : 0 < (p:ℝ) := zero_lt_one.trans_le h
    have hm : placePrimeMass L g p ∈ Set.Icc (0:ℝ) 1 := by
      unfold placePrimeMass
      rw [dite_eq_left hp]
      exact rationalPlaceMass_mem p g
    have hl := Real.log_nonneg h
    have hd := sub_nonneg.mpr h
    have hm0 := hm.1
    unfold placeLogWeight
    refine ⟨by positivity, (div_le_iff₀ (sq_pos_of_pos hpos)).mpr ?_⟩
    rw [one_mul, sq]
    exact mul_le_mul ((mul_le_of_le_one_left hl hm.2).trans
      ((Real.log_le_sub_one_of_pos hpos).trans (sub_le_self _ zero_le_one)))
      (sub_le_self _ zero_le_one) hd hpos.le
  · simp [placeLogWeight,placePrimeMass,hp]

noncomputable def movingPlaceTerm (g : L ≃ₐ[ℚ] L) (v : ℝ≥0) (b Y : ℝ) (p : ℕ) : ℝ :=
  placeLogWeight g p * normalWindow v b (Real.log p - Y)

theorem movingPlaceTerm_nonneg (g : L ≃ₐ[ℚ] L) (v : ℝ≥0) {b : ℝ} (hb : 0 ≤ b)
    (Y : ℝ) (p : ℕ) : 0 ≤ movingPlaceTerm g v b Y p :=
  mul_nonneg (placeLogWeight_mem g p).1 (normalWindow_nonneg v hb _)

theorem movingPlaceTerm_tail (g : L ≃ₐ[ℚ] L) {v : ℝ≥0} (hv : 1 ≤ (v:ℝ))
    {a b R Y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {p : ℕ} (hx : R < |Real.log p - Y|) :
    movingPlaceTerm g v b Y p ≤
      b * Real.exp ((2+a)^2 * v / 2 - a*(R-b) + 2*Y) * (1/(p:ℝ)^2) := by
  by_cases hp : p = 0
  · simp [hp, movingPlaceTerm, placeLogWeight, placePrimeMass]
  have hpos : 0 < (p:ℝ) := by positivity
  unfold movingPlaceTerm
  apply le_trans (mul_le_of_le_one_left (normalWindow_nonneg _ hb _) (placeLogWeight_mem g p).2)
  apply le_trans (normalWindow_tilt hv ha hb hx)
  rw [show (2+a)^2 * (v:ℝ) / 2 - a*(R-b) - 2*(Real.log p - Y) =
    (2+a)^2 * v / 2 - a*(R-b) + 2*Y - (Real.log p + Real.log p) by ring,
    Real.exp_sub,Real.exp_add (Real.log p) (Real.log p),Real.exp_log hpos,sq (p:ℝ)]
  exact le_of_eq (by ring)

end FormalDerivativeRiemann.Dedekind
