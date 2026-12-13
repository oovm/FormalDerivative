import FormalDerivativeRiemann.DedekindFrobTrimmedComparison

/-! A common assignment on the whole dilation band follows from explicit scalar budgets. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset Polynomial FormalDerivativeElementary

open scoped Classical
attribute [local instance] FormalDerivativeElementary.complexSplitLift
  FormalDerivativeElementary.splittingLiftField

variable {K : Type*} [Field K] [NumberField K]

/-- A single application of the deterministic selection theorem. All hypotheses
other than the original smooth excess and the sample bounds are scalar budgets. -/
theorem smoothPrimeBand.choose_trimmed_lifts {ω : ℕ → ℝ} {d q n m N : ℕ}
    {U : Finset ℝ} {w D V ε t δ : ℝ} {P : Finset ℕ}
    (hs : smoothPrimeBand ω d q (q^n) m U w)
    (hq : 1 < q) (hn : 0 < n) (hN : 0 < N) (hε : 0 < ε)
    (hD : 0 ≤ D) (hV : 0 ≤ V) (ht : 0 < t) (htD : t*D ≤ 1)
    (hP : ∀ p ∈ P, 0 < p ∧ (p:ℝ) ≤ V) (hω : ∀ p ∈ P, ω p ∈ Set.Icc (0:ℝ) D)
    (hsub : ∀ s : ℝ, inLogBand U w s →
      logBandPrimes (logPrimeScale (q^n) m - Real.log s) (Real.log (q^n : ℕ)/2) ⊆ P)
    (hfit : (N:ℝ) * (P.card:ℝ)^2 * (6*ε) ≤ Real.log q/N/2)
    (htrim : 2*ε < Real.log q/N/2) (hsmall : V * (2*(Real.log q/N)) < 1)
    (hsize : ((4 * (N * ((2*n) * P.card)) + 1 : ℕ) : ℝ) < Real.exp (t*δ))
    (hbudget : Real.log q / d + ((q^n : ℕ):ℝ) / m + δ ≤ (1-t*D) *
      (Real.log q / d + 2 * (((q^n : ℕ):ℝ) / m) -
        ((P.card:ℝ) * D * (2*(Real.log q/N)) + (2*(n:ℝ)+1)*D))) :
    ∃ (c : ℕ → ℝ) (f : ℕ → ℤ), dispersedMesh P (fun p : ℕ => Real.log p) N (Real.log q) ε c ∧
      (∀ i, f i ∈ liftPeriods n) ∧ ∀ s : ℝ, inLogBand U w s →
        Real.log q / d + ((q^n : ℕ):ℝ) / m <
          ∑ i ∈ range N, liftPrimeScore P ω (logPrimeScale (q^n) m) q
            (fun j => c j + ε) (fun j => c (j+1) - ε) i (Real.log s) (f i) := by
  obtain ⟨W,hw,hlip,hm,hwin⟩ := hs
  obtain ⟨c,hc,hcell,hedge⟩ :=
    logMesh_score_and_boundary hP hD hω hV hN hq hε hfit htrim hsmall
  let T := logPrimeScale (q^n) m
  let H := Real.log '' {s : ℝ | inLogBand U w s}
  have hA : (liftPeriods n).Nonempty := card_pos.mp (by rw [liftPeriods_card]; omega)
  have hcount : ((4 * ((range N).card * ((liftPeriods n).card * P.card)) + 1 : ℕ) : ℝ)
      < Real.exp (t*δ) := by rwa [card_range,liftPeriods_card]
  have hgap : ∀ x ∈ H, Real.log q / d + ((q^n : ℕ):ℝ) / m + δ ≤ (1-t*D) *
      ∑ i ∈ range N, ∑ k ∈ liftPeriods n, W (c i + k*Real.log q) *
        liftPrimeScore P ω T q (fun j => c j + ε) (fun j => c (j+1)-ε) i x k := by
    rintro _ ⟨s,hs,rfl⟩
    have hcmp := trimmed_prime_comparison hN hq hn hc hω hw hlip hm (hsub s hs)
      (hedge (edgePeriods n) (Real.log s - T))
    exact hbudget.trans (mul_le_mul_of_nonneg_left
      (sub_le_iff_le_add.mpr ((hwin s hs).le.trans hcmp)) (sub_nonneg.mpr htD))
  obtain ⟨f,hf,hall⟩ := choose_prime_lifts (range N) (liftPeriods n) P H ω T q
    (fun j => c j + ε) (fun j => c (j+1)-ε) c W hA ht hw (fun x => hm x _)
    (fun i hi x _ k _ => hcell i (mem_range.mp hi) T x k) hgap hcount
  exact ⟨c,f,hc,hf,fun s hs => hall _ ⟨s,hs,rfl⟩⟩

end FormalDerivativeRiemann.Dedekind
