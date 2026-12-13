import FormalDerivativeRiemann.DedekindFrobPermutationAnalytic

/-! The pole set is exact, independent of the window and finite on compact subregions. -/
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

theorem permutationKernel_singular (θ : 𝓞 K) (v : ℝ≥0) {b : ℝ} (hb : 0 < b)
    (Y : ℝ) {s : ℂ} (hs : -(1/2) < s.re) :
    ¬ AnalyticAt ℂ (permutationKernel θ v b Y) s ↔ s = 0 ∨ continuedZeta K (s+1) = 0 := by
  constructor
  · contrapose!
    exact fun h => permutationKernel_analytic θ v b Y hs h.1 h.2
  intro h ha
  have hlim : Tendsto (fun z => (z-s)*permutationKernel θ v b Y z) (𝓝[≠] s) (𝓝 0) := by
    have hc : ContinuousAt (fun z => (z-s)*permutationKernel θ v b Y z) s :=
      (continuousAt_id.sub continuousAt_const).mul ha.continuousAt
    simpa only [sub_self,zero_mul] using hc.continuousWithinAt (s := {s}ᶜ) |>.tendsto
  by_cases hn : s = 0
  · subst s
    simp only [sub_zero] at hlim
    exact (show (b:ℂ) ≠ 0 by exact_mod_cast hb.ne')
      (tendsto_nhds_unique (permutationKernel_main θ v b Y) hlim)
  have hz := h.resolve_left hn
  have hw : 1/2 < (s+1).re := by rw [add_re,one_re]; linarith
  have ht : (s+1).re < 1 := by
    by_contra! hge
    exact continuedZeta_ne_zero_of_one_le K hge (by simpa using hn) hz
  obtain ⟨m,_,_,hm⟩ := permutationKernel_zero θ v hb Y hw ht hz
  dsimp only at hm
  rw [add_sub_cancel_right] at hm
  exact hm.1 (tendsto_nhds_unique hm.2 hlim)

def shiftedZetaPoles (K : Type*) [Field K] [NumberField K] : Set ℂ :=
  {s | -(1/2) < s.re ∧ (s = 0 ∨ continuedZeta K (s+1) = 0)}

theorem shiftedZetaPoles_countable (K : Type*) [Field K] [NumberField K] :
    (shiftedZetaPoles K).Countable := by
  have h : MeromorphicOn (permutationKernel (0 : 𝓞 K) 0 1 0) {s | -(1/2) < s.re} :=
    fun _ hs => permutationKernel_meromorphic _ _ _ _ hs
  apply Set.Countable.mono _ h.countable_compl_analyticAt_inter
  intro z hz
  exact ⟨(permutationKernel_singular (0 : 𝓞 K) 0 zero_lt_one 0 hz.1).mpr hz.2,hz.1⟩

theorem shiftedZetaPoles_finite (K : Type*) [Field K] [NumberField K]
    {S : Set ℂ} (hc : IsCompact S) (hs : ∀ s ∈ S, -(1/2) < s.re) :
    (S ∩ shiftedZetaPoles K).Finite := by
  let f := permutationKernel (0 : 𝓞 K) 0 1 0
  have h : MeromorphicOn f S := fun z hz => permutationKernel_meromorphic _ _ _ _ (hs z hz)
  have hd : {s | AnalyticAt ℂ f s} ∈ codiscreteWithin S :=
    MeromorphicOn.eventually_codiscreteWithin_analyticAt f h
  exact (hc.finite_sdiff_of_mem_codiscreteWithin hd).subset fun _ hx =>
    ⟨hx.1,(permutationKernel_singular (0 : 𝓞 K) 0 zero_lt_one 0 hx.2.1).mpr hx.2.2⟩

end FormalDerivativeRiemann.Dedekind
