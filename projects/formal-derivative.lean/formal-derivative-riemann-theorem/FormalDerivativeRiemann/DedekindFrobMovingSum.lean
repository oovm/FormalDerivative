import FormalDerivativeRiemann.DedekindFrobMovingTerm

/-! Absolute convergence and an explicit total cutoff loss for all primes, uniform in the number field and automorphism. -/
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

theorem movingPlaceTerm_summable (g : L ≃ₐ[ℚ] L) {v : ℝ≥0} (hv : 1 ≤ (v:ℝ))
    {b : ℝ} (hb : 0 ≤ b) (Y : ℝ) : Summable (movingPlaceTerm g v b Y) := by
  have hs := (Real.summable_one_div_nat_pow (p := 2)).mpr (by decide)
  exact Summable.of_nonneg_of_le (movingPlaceTerm_nonneg g v hb Y)
    (fun p => movingPlaceTerm_tail g hv (le_refl 0) hb
      (show -1 < |Real.log p - Y| from (by norm_num : (-1:ℝ) < 0).trans_le (abs_nonneg _)))
    (hs.mul_left _)

noncomputable def cutPlaceTerm (g : L ≃ₐ[ℚ] L) (v : ℝ≥0) (b Y R : ℝ) (p : ℕ) : ℝ :=
  if |Real.log p - Y| ≤ R then movingPlaceTerm g v b Y p else 0

theorem cutPlaceTerm_bounds (g : L ≃ₐ[ℚ] L) (v : ℝ≥0) {b : ℝ} (hb : 0 ≤ b)
    (Y R : ℝ) (p : ℕ) :
    cutPlaceTerm g v b Y R p ∈ Set.Icc 0 (movingPlaceTerm g v b Y p) := by
  have hn := movingPlaceTerm_nonneg g v hb Y p
  unfold cutPlaceTerm
  split <;> simp [hn]

theorem movingPlace_cut_error (g : L ≃ₐ[ℚ] L) {v : ℝ≥0} (hv : 1 ≤ (v:ℝ))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (Y R : ℝ) :
    (∑' p, movingPlaceTerm g v b Y p) - (∑' p, cutPlaceTerm g v b Y R p) ∈
      Set.Icc 0 (b * Real.exp ((2+a)^2 * v / 2 - a*(R-b) + 2*Y) *
        ∑' n : ℕ, 1/(n:ℝ)^2) := by
  have h := movingPlaceTerm_summable g hv hb Y
  have hc := Summable.of_nonneg_of_le (fun p => (cutPlaceTerm_bounds g v hb Y R p).1)
    (fun p => (cutPlaceTerm_bounds g v hb Y R p).2) h
  refine ⟨sub_nonneg.mpr (hc.tsum_le_tsum (fun p => (cutPlaceTerm_bounds g v hb Y R p).2) h),?_⟩
  rw [← h.tsum_sub hc,← tsum_mul_left]
  refine (h.sub hc).tsum_le_tsum (fun p => ?_)
    (((Real.summable_one_div_nat_pow (p := 2)).mpr (by decide)).mul_left _)
  simp only [cutPlaceTerm]
  split
  · rw [sub_self]
    positivity
  · rename_i hx
    rw [sub_zero]
    exact movingPlaceTerm_tail g hv ha hb (lt_of_not_ge hx)

end FormalDerivativeRiemann.Dedekind
