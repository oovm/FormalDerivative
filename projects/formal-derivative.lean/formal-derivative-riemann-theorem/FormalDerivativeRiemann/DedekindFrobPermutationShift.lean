import FormalDerivativeRiemann.DedekindFrobPermutationSeries

/-! Transport the signed residues to the exact Laplace coordinate used in vertical inversion. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset Polynomial FormalDerivativeElementary

open scoped Classical
attribute [local instance] FormalDerivativeElementary.complexSplitLift
  FormalDerivativeElementary.splittingLiftField

variable {K : Type*} [Field K] [NumberField K]

noncomputable def permutationShift (θ : 𝓞 K) (s : ℂ) : ℂ :=
  permutationContinuation θ (s+1)

theorem permutationShift_meromorphic (θ : 𝓞 K) {s : ℂ} (hs : -(1/2) < s.re) :
    MeromorphicAt (permutationShift θ) s := by
  have hw : 1/2 < (s+1).re := by rw [add_re,one_re]; linarith
  change MeromorphicAt (permutationContinuation θ ∘ (fun z : ℂ => z+1)) s
  exact MeromorphicAt.comp_analyticAt (f := permutationContinuation θ)
    (g := fun z : ℂ => z+1) (x := s) (permutationContinuation_meromorphic θ hw)
    (analyticAt_id.add analyticAt_const)

theorem permutationShift_residue (θ : 𝓞 K) {ρ a : ℂ} {R : ℂ → ℂ}
    (hR : AnalyticAt ℂ R ρ)
    (h : ∀ᶠ w in 𝓝[≠] ρ, linearContinuation K w = a/(w-ρ) + R w) :
    Tendsto (fun s => (s-(ρ-1))*permutationShift θ s) (𝓝[≠] (ρ-1)) (𝓝 a) := by
  have ht : Tendsto (fun s : ℂ => s+1) (𝓝[≠] (ρ-1)) (𝓝[≠] ρ) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa only [sub_add_cancel] using
        (show ContinuousAt (fun s : ℂ => s+1) (ρ-1) by fun_prop).continuousWithinAt
          (s := {ρ-1}ᶜ) |>.tendsto
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact fun he => hs (eq_sub_of_add_eq he)
  have ha : AnalyticAt ℂ (fun w => R w + permutationException θ w) ρ :=
    hR.add (permutationException_analytic θ ρ)
  have he : ∀ᶠ w in 𝓝[≠] ρ, permutationContinuation θ w =
      a/(w-ρ) + (R w + permutationException θ w) := by
    filter_upwards [h] with w hw
    rw [permutationContinuation,hw,add_assoc]
  refine ((principal_part_limit ha he).comp ht).congr' (Eventually.of_forall fun s => ?_)
  simp only [Function.comp_apply,permutationShift]
  ring_nf

theorem permutationShift_main (θ : 𝓞 K) :
    Tendsto (fun s => s * permutationShift θ s) (𝓝[≠] (0:ℂ)) (𝓝 1) := by
  obtain ⟨R,hR,h⟩ := linearContinuation_one_principal K
  simpa only [sub_self,sub_zero] using permutationShift_residue θ hR h

theorem permutationShift_zero (θ : 𝓞 K) {ρ : ℂ} (hp : 1/2 < ρ.re) (hlt : ρ.re < 1)
    (hz : continuedZeta K ρ = 0) :
    ∃ m : ℤ, 0 < m ∧ meromorphicOrderAt (continuedZeta K) ρ = m ∧
      Tendsto (fun s => (s-(ρ-1))*permutationShift θ s) (𝓝[≠] (ρ-1)) (𝓝 (-(m:ℂ))) := by
  obtain ⟨m,hm,ho,R,hR,h⟩ := linearContinuation_zero_principal K hp hlt hz
  exact ⟨m,hm,ho,permutationShift_residue θ hR h⟩

end FormalDerivativeRiemann.Dedekind
