import FormalDerivativeRiemann.DedekindFrobCommonSample

/-! Remove the moving support and individual prime costs from the rounding hypotheses. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset Polynomial FormalDerivativeElementary

open scoped Classical
attribute [local instance] FormalDerivativeElementary.complexSplitLift
  FormalDerivativeElementary.splittingLiftField

variable {K : Type*} [Field K] [NumberField K]

set_option maxRecDepth 4096 in
/-- Only scalar parameters remain after fixing the original prime weights.
V may be any upper bound for both the sample size and its largest member. -/
theorem smoothPrimeBand.choose_sample_lifts {ω : ℕ → ℝ} {d q n B m N : ℕ}
    {U : Finset ℝ} {w D V ε t δ : ℝ} (hs : smoothPrimeBand ω d q B m U w)
    (hu : ∀ u ∈ U, 0 ≤ u ∧ u+w ≤ Real.log B)
    (hw : ∀ p : ℕ, p.Prime → ω p ∈ Set.Icc 0 (Real.log p / p))
    (hq : 1 < q) (hn : 0 < n) (hB : B = q^n) (hm : 0 < m)
    (hN : 0 < N) (hε : 0 < ε) (hD : 0 ≤ D) (ht : 0 < t) (htD : t*D ≤ 1)
    (hV : (m:ℝ)^2 * (B:ℝ)^101 ≤ V)
    (hweight : Real.log ((m:ℝ)^2 * (B:ℝ)^101) / ((m:ℝ)^2 * (B:ℝ)^98) ≤ D)
    (hfit : (N:ℝ) * V^2 * (6*ε) ≤ Real.log q/N/2)
    (htrim : 2*ε < Real.log q/N/2) (hsmall : V * (2*(Real.log q/N)) < 1)
    (hsize : 8 * (N:ℝ) * n * V + 1 < Real.exp (t*δ))
    (hbudget : Real.log q / d + (B:ℝ)/m + δ ≤ (1-t*D) *
      (Real.log q / d + 2*((B:ℝ)/m) - (V*D*(2*(Real.log q/N)) + (2*(n:ℝ)+1)*D))) :
    ∃ (c : ℕ → ℝ) (f : ℕ → ℤ),
      dispersedMesh (commonPrimeSample B m) (fun p : ℕ => Real.log p) N (Real.log q) ε c ∧
      (∀ i, f i ∈ liftPeriods n) ∧ ∀ s : ℝ, inLogBand U w s →
        Real.log q / d + (B:ℝ)/m <
          ∑ i ∈ range N, liftPrimeScore (commonPrimeSample B m) ω (logPrimeScale B m) q
            (fun j => c j + ε) (fun j => c (j+1) - ε) i (Real.log s) (f i) := by
  subst B
  have hb : 0 < q^n := pow_pos (by omega) _
  have hl := Real.log_pos (show (1:ℝ) < q by exact_mod_cast hq)
  let P := commonPrimeSample (q^n) m
  have hcard : (P.card:ℝ) ≤ V := by
    refine le_trans ?_ hV
    exact_mod_cast commonPrimeSample_card hb hm
  have hv := (Nat.cast_nonneg (α := ℝ) P.card).trans hcard
  have hp (p : ℕ) (h : p ∈ P) := commonPrimeSample_bounds hb hm hw h
  refine hs.choose_trimmed_lifts (P := P) (δ := δ) hq hn hN hε hD hv ht htD
    (fun p h => ⟨(hp p h).1.1,(hp p h).1.2.trans hV⟩)
    (fun p h => ⟨(hp p h).2.1,(hp p h).2.2.trans hweight⟩)
    (fun s h => commonPrimeSample_covers hb hm (inLogBand.bounds (Nat.cast_pos.mpr hb) hu h))
    ?_ htrim hsmall ?_ ?_
  · exact le_trans (by gcongr) hfit
  · push_cast
    have hh := mul_le_mul_of_nonneg_left hcard (by positivity : 0 ≤ 8*(N:ℝ)*n)
    linarith only [hh,hsize]
  · refine hbudget.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) (sub_nonneg.mpr htD))
    gcongr

end FormalDerivativeRiemann.Dedekind
