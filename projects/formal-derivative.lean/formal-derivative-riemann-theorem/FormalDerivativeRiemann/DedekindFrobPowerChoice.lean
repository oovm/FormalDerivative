import FormalDerivativeRiemann.DedekindFrobPowerBounds

/-! Discharge every numeric rounding hypothesis at a fixed power scale. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset Polynomial FormalDerivativeElementary

open scoped Classical
attribute [local instance] FormalDerivativeElementary.complexSplitLift
  FormalDerivativeElementary.splittingLiftField

variable {K : Type*} [Field K] [NumberField K]

/-- A single assignment of lifted, trimmed cells at the prescribed power scale.
There are no free mesh or probabilistic parameters left. -/
def trimmedPowerBand (ω : ℕ → ℝ) (d q n B m : ℕ) (U : Finset ℝ) (w : ℝ) : Prop :=
  ∃ (c : ℕ → ℝ) (f : ℕ → ℤ),
    dispersedMesh (commonPrimeSample B m) (fun p : ℕ => Real.log p)
      (m^4) (Real.log q) (1/(m:ℝ)^20) c ∧
    (∀ i, f i ∈ liftPeriods n) ∧ ∀ s : ℝ, inLogBand U w s →
      Real.log q / d + (B:ℝ)/m <
        ∑ i ∈ range (m^4), liftPrimeScore (commonPrimeSample B m) ω (logPrimeScale B m) q
          (fun j => c j + 1/(m:ℝ)^20) (fun j => c (j+1) - 1/(m:ℝ)^20) i (Real.log s) (f i)

set_option maxRecDepth 4096 in
theorem smoothPrimeBand.to_trimmed_power {ω : ℕ → ℝ} {d q n B m J : ℕ}
    {U : Finset ℝ} {w : ℝ} (hs : smoothPrimeBand ω d q B m U w)
    (hu : ∀ u ∈ U, 0 ≤ u ∧ u+w ≤ Real.log B)
    (hw : ∀ p : ℕ, p.Prime → ω p ∈ Set.Icc 0 (Real.log p / p))
    (hq : 1 < q) (hn : 0 < n) (hB : B = q^n) (hm : m = B^J)
    (hJ : 101 ≤ J) (hb : 1000*(J+1) ≤ B) :
    trimmedPowerBand ω d q n B m U w := by
  obtain ⟨h32,hbm,hL,hlm,hnB,ha⟩ := log_power_rounding_bounds (d := d) hq hn hB hJ hb
  have he : (m:ℝ) = (B:ℝ)^J := by rw [hm,Nat.cast_pow]
  rw [← he] at hbm hlm
  have bp : 0 < B := by omega
  have mp : 0 < m := by rw [hm]; positivity
  have hl : Real.log q ≤ B := by
    have hh := Nat.pow_le_pow_right (show 0 < q by omega) hn
    have hqB : (q:ℝ) ≤ B := by exact_mod_cast (show q ≤ B by rw [hB]; simpa using hh)
    exact (Real.log_le_sub_one_of_pos (by exact_mod_cast (show 0 < q by omega))).trans
      (by linarith only [hqB])
  obtain ⟨hbase,hlog,hsize⟩ := power_test_and_weight hJ (by exact_mod_cast hb) he hnB
  obtain ⟨hfit,htrim,hsmall⟩ := power_mesh_fit (h32.trans hbm) hL hlm
  obtain ⟨htD,hbudget⟩ := power_score_budget h32 hbm (by linarith only [hL]) hl hnB ha
  have hV : (m:ℝ)^2 * (B:ℝ)^101 ≤ (m:ℝ)^3 := by
    rw [pow_succ (m:ℝ) 2]
    exact mul_le_mul_of_nonneg_left hbase (sq_nonneg _)
  have hweight : Real.log ((m:ℝ)^2 * (B:ℝ)^101) / ((m:ℝ)^2 * (B:ℝ)^98) ≤
      1/((m:ℝ)^2 * (B:ℝ)^4) := by
    refine (div_le_div_of_nonneg_right hlog (by positivity : 0 ≤ (m:ℝ)^2*(B:ℝ)^98)).trans_eq ?_
    field_simp
  refine hs.choose_sample_lifts (N := m^4) (ε := 1/(m:ℝ)^20) (δ := (B:ℝ)/(4*m))
    hu hw hq hn hB mp (by positivity) (by positivity) (by positivity) (by positivity)
    htD hV hweight ?_ ?_ ?_ ?_ ?_
  · rw [Nat.cast_pow]; exact hfit
  · rw [Nat.cast_pow]; exact htrim
  · rw [Nat.cast_pow]; exact hsmall
  · rw [Nat.cast_pow]; exact hsize
  · rw [Nat.cast_pow]; exact hbudget

end FormalDerivativeRiemann.Dedekind
