import FormalDerivativeRiemann.DedekindFrobChannelCount
import FormalDerivativeRiemann.DedekindPrimitivePolynomial

/-! Any right-hand zero yields sustained positive excess in a natural prime-count channel of the field or of the rationals. -/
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

def positiveChannelRun (K : Type*) [Field K] [NumberField K] (z : ℂ) (r b : ℝ) : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∃ L η k : ℝ, 1 ≤ L ∧ 0 < η ∧ 0 < k ∧
    ∀ᶠ T : ℝ in atTop, ∀ (v : ℝ≥0) (u : ℝ), (v:ℝ) = c*T → -T+L ≤ u → u ≤ T/2 →
    ∃ t : ℝ, ∃ moved : Bool, 0 ≤ t ∧ t+η ≤ L ∧
      ∀ h ∈ Set.Icc (0:ℝ) η, ∀ R ∈ Set.Icc (r*T) (T/4),
        k * Real.exp (c*T*(z.re^2-z.im^2)/2 + z.re*(T-u)) ≤
          channelExcess K moved v b (T-u+(t+h)) R

theorem rational_channel_run {z : ℂ} (hz : z ∈ shiftedZetaPoles ℚ) (hn : z ≠ 0)
    {r b : ℝ} (hr : 0 < r) (hb : 0 < b) : positiveChannelRun ℚ z r b := by
  obtain ⟨α,_,_,_,hα⟩ := exists_primitive_polynomial ℚ
  obtain ⟨c₀,hc₀,h⟩ := rational_positive_interval α hα hr hb hz hn
  refine ⟨c₀,hc₀,?_⟩
  intro c hc hc'
  obtain ⟨L,η,k,hL,hη,hk,hT⟩ := h c hc hc'
  refine ⟨L,η,k,hL,hη,hk,?_⟩
  filter_upwards [hT,logBand_large (frobThreshold α)] with T ht hlarge
  intro v u hv hu hu'
  obtain ⟨t,ht0,ht',hp⟩ := ht v u hv hu hu'
  refine ⟨t,false,ht0,ht',?_⟩
  intro x hx R hR
  rw [channelExcess_fixed α hα v b _ R (hlarge _ R (by linarith only [hu',ht0,hx.1]) hR.2)]
  exact hp x hx R hR.1

theorem quiet_channel_run (hquiet : ∀ w ∈ shiftedZetaPoles ℚ, w = 0)
    {z : ℂ} (hz : z ∈ shiftedZetaPoles K) (hn : z ≠ 0)
    {r b : ℝ} (hr : 0 < r) (hb : 0 < b) : positiveChannelRun K z r b := by
  obtain ⟨α,_,_,_,hα⟩ := exists_primitive_polynomial ℚ
  obtain ⟨θ,_,_,_,he⟩ := exists_primitive_polynomial K
  have hd : 0 < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  obtain ⟨c₀,hc₀,h⟩ := permutation_pair_positive θ he α hα hquiet hd hr hb zero_lt_one hz hn
  refine ⟨c₀,hc₀,?_⟩
  intro c hc hc'
  obtain ⟨η,k,hη,hk,hT⟩ := h c hc hc'
  refine ⟨1,η,k,le_rfl,hη,hk,?_⟩
  filter_upwards [hT,logBand_large (max (frobThreshold θ) (frobThreshold α))] with T ht hlarge
  intro v u hv hu hu'
  obtain ⟨t,m,ht0,ht',hp⟩ := ht v u hv hu hu'
  refine ⟨t,m,ht0,ht',?_⟩
  intro x hx R hR
  rw [channelExcess_pair θ he α hα m v b _ R (hlarge _ R (by linarith only [hu',ht0,hx.1]) hR.2)]
  exact hp x hx R hR.1

theorem positive_channel_dichotomy {ρ : ℂ} (hz : continuedZeta K ρ = 0)
    (hlo : 1/2 < ρ.re) (hhi : ρ.re < 1) :
    (∀ r ∈ Set.Ioc (0:ℝ) (1/4), ∀ b : ℝ, 0 < b → positiveChannelRun K (ρ-1) r b) ∨
    ∃ w ∈ shiftedZetaPoles ℚ, w ≠ 0 ∧
      ∀ r ∈ Set.Ioc (0:ℝ) (1/4), ∀ b : ℝ, 0 < b → positiveChannelRun ℚ w r b := by
  by_cases hq : ∀ w ∈ shiftedZetaPoles ℚ, w = 0
  · have hn : ρ-1 ≠ 0 := sub_ne_zero.mpr (fun h => by simp [h] at hhi)
    have hp : ρ-1 ∈ shiftedZetaPoles K :=
      ⟨by rw [sub_re,one_re]; linarith,Or.inr (by simpa using hz)⟩
    exact Or.inl fun _ hr _ hb => quiet_channel_run hq hp hn hr.1 hb
  push Not at hq
  obtain ⟨w,hw,hn⟩ := hq
  exact Or.inr ⟨w,hw,hn,fun _ hr _ hb => rational_channel_run hw hn hr.1 hb⟩

end FormalDerivativeRiemann.Dedekind
