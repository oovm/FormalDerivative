import FormalDerivativeRiemann.DedekindFrobTrimmedReindex

/-! Compare the analytic window with the sampled lift score with explicit width and boundary charges. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset Polynomial FormalDerivativeElementary

open scoped Classical
attribute [local instance] FormalDerivativeElementary.complexSplitLift
  FormalDerivativeElementary.splittingLiftField

variable {K : Type*} [Field K] [NumberField K]

/-- Loss bound on exactly the closed prime window at a given log dilation.
It is uniform in the dilation and only uses the mass of the ambient sample. -/
theorem trimmed_prime_comparison {P : Finset ℕ} {ω : ℕ → ℝ} {T x D ε : ℝ}
    {q N n : ℕ} {c : ℕ → ℝ} {W : ℝ → ℝ} (hN : 0 < N) (hq : 1 < q) (hn : 0 < n)
    (hc : dispersedMesh P (fun p : ℕ => Real.log p) N (Real.log q) ε c)
    (hω : ∀ p ∈ P, ω p ∈ Set.Icc (0:ℝ) D)
    (hw : ∀ z, 0 ≤ W z) (hlip : ∀ u v, |W u - W v| ≤ |u-v|)
    (hm : ∀ z : ℝ, ∀ A : Finset ℤ, ∑ k ∈ A, W (z + k*Real.log q) ≤ 1)
    (hsub : logBandPrimes (T-x) (Real.log (q^n : ℕ)/2) ⊆ P)
    (hedge : ∑ p ∈ boundaryHits P (fun p : ℕ => Real.log p) N c
      (Real.log q) ε (edgePeriods n) (x-T), ω p ≤ (edgePeriods n).card * D) :
    (∑ p ∈ logBandPrimes (T-x) (Real.log (q^n : ℕ)/2), ω p * W (Real.log p - T + x)) ≤
      (∑ i ∈ range N, ∑ k ∈ liftPeriods n, W (c i + k*Real.log q) *
        liftPrimeScore P ω T q (fun j => c j + ε) (fun j => c (j+1)-ε) i x k) +
        ((P.card:ℝ) * D * (2*(Real.log q/N)) + (2*(n:ℝ)+1)*D) := by
  have hL := Real.log_pos (show (1:ℝ) < q by exact_mod_cast hq)
  have hcap (z : ℝ) : W z ≤ 1 := by simpa using hm z {0}
  have hz (p : ℕ) (hp : p ∈ logBandPrimes (T-x) (Real.log (q^n : ℕ)/2)) :
      |Real.log p + (x-T)| ≤ n * Real.log q / 2 := by
    have hh := (mem_logBandPrimes.mp hp).2
    rwa [Nat.cast_pow,Real.log_pow,show Real.log p - (T-x) = Real.log p + (x-T) by ring] at hh
  have h := hc.sample_sum hN hL hn hw hcap hlip ω (fun p hp => (hω p hp).1) hsub hz
  have htot : ∑ p ∈ P, ω p ≤ (P.card:ℝ) * D := by
    simpa only [sum_const,nsmul_eq_mul] using
      (sum_le_sum (s := P) (g := fun _ => D) (fun p hp => (hω p hp).2))
  rw [← trimmed_prime_reindex,← add_assoc]
  have he := hedge
  rw [edgePeriods_card] at he
  push_cast at he
  have hlhs : ∀ p : ℕ, Real.log p - T + x = Real.log p + (x-T) := fun p => by ring
  simp_rw [hlhs]
  exact h.trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right htot (by positivity))) he)

end FormalDerivativeRiemann.Dedekind
