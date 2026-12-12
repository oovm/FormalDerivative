import FormalDerivativeRiemann.DedekindCRTEquivalence

/-!
# 从光滑读数的商和实轴类数公式确定 s=1 处的复留数
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex Filter Topology Asymptotics MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem realApproachOne :
    Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 1) (𝓝[≠] 1) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using ((continuous_ofReal.tendsto (1 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 1)))
  filter_upwards [self_mem_nhdsWithin] with x hx
  change 1 < x at hx
  change (x : ℂ) ≠ 1
  exact_mod_cast hx.ne'

theorem continuedZeta_meromorphic_one : MeromorphicAt (continuedZeta K) 1 := by
  let W := Classical.choice (logWeight_nonempty K)
  have h₁ : (1 : ℂ) ∈ {s : ℂ | 0 < s.re} := by simp
  have hu : AnalyticAt ℂ (smoothReadout W 2 (Module.finrank ℚ K)) 1 := by
    have hd : DifferentiableOn ℂ (smoothReadout W 2 (Module.finrank ℚ K))
        {s : ℂ | 0 < s.re} := fun s hs => (smoothReadout_differentiable W 2 hs).differentiableWithinAt
    exact hd.analyticOnNhd (isOpen_lt continuous_const continuous_re) 1 h₁
  have hv := (zetaScale_differentiable K 2).analyticAt (1 : ℂ)
  have hn : ∀ᶠ s : ℂ in 𝓝[≠] 1, zetaScale K 2 s ≠ 0 := by
    rcases hv.meromorphicAt.eventually_eq_zero_or_eventually_ne_zero with he | he
    · obtain ⟨x,hx,hx'⟩ := ((realApproachOne.eventually he).and self_mem_nhdsWithin).exists
      exact (zetaScale_nonzero K (by decide : 1 < 2)
        (s := (x : ℂ)) (by rw [ofReal_re]; exact (show 1 < x from hx').ne') hx).elim
    exact he
  apply (hu.meromorphicAt.div hv.meromorphicAt).congr
  filter_upwards [hn, self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    ((isOpen_lt continuous_const continuous_re).mem_nhds h₁)] with z hz he hp
  exact (continuedZeta_eq_readout K W hp he (by decide : 1 < 2) hz).symm

theorem continuedZeta_residue :
    Tendsto (fun z : ℂ => (z-1) * continuedZeta K z) (𝓝[≠] 1)
      (𝓝 (dedekindZeta_residue K : ℂ)) := by
  let F (z : ℂ) := (z-1) * continuedZeta K z
  have hm : MeromorphicAt F 1 :=
    (analyticAt_id.sub analyticAt_const).meromorphicAt.mul (continuedZeta_meromorphic_one K)
  have hr : Tendsto (fun x : ℝ => F x) (𝓝[>] 1) (𝓝 (dedekindZeta_residue K : ℂ)) := by
    refine (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp only [F, continuedZeta_eq_series K (s := x) (show 1 < (x : ℂ).re from hx)]
  have hge : 0 ≤ meromorphicOrderAt F 1 := by
    by_contra! h
    have ht := tendsto_cobounded_of_meromorphicOrderAt_neg h
    rw [← tendsto_norm_atTop_iff_cobounded] at ht
    exact not_tendsto_atTop_of_tendsto_nhds hr.norm (ht.comp realApproachOne)
  obtain ⟨c,hc⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg hm hge
  have he := tendsto_nhds_unique (hc.comp realApproachOne) hr
  exact he ▸ hc

end FormalDerivativeRiemann.Dedekind
