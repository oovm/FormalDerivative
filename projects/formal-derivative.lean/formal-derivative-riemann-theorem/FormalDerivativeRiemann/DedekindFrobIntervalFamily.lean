import FormalDerivativeRiemann.DedekindFrobChannelBlocks
import FormalDerivativeElementary.SpacedGridBudget

/-! For each large scale a single automorphism works on linearly many separated intervals of a fixed width, for every admissible cutoff radius. -/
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

def placeIntervalFamily (P : ℚ[X]) (g : P.Gal) (v : ℝ≥0)
    (T κ r b β w C : ℝ) : Prop :=
  ∃ S : Finset ℝ, T ≤ Fintype.card P.Gal * (S.card:ℝ) ∧ (S.card:ℝ) ≤ C*T ∧
    spacedStarts S w ∧ ∀ x ∈ S, T-κ*T ≤ x ∧ x+w ≤ T ∧
      ∀ Y ∈ Set.Icc x (x+w), ∀ R ∈ Set.Icc (r*T) (T/4),
        Real.exp (-β*T) < placeWindowExcess P g v b Y R

theorem placeIntervalFamily_of_run (θ : 𝓞 K) (he : 0 < θ.exponent)
    (hd : (minpoly ℚ (θ:K)).natDegree = Module.finrank ℚ K)
    {z : ℂ} {r b κ β : ℝ} (hr : r ∈ Set.Ioc (0:ℝ) (1/4)) (hb : 0 < b)
    (hκ : κ ∈ Set.Ioc (0:ℝ) (1/2)) (hx : z.re ≤ 0) (hβ : -z.re < β)
    (hβ' : β < 1/2) (h : positiveChannelRun K z r b) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∃ w C : ℝ, 0 < w ∧ 0 < C ∧ ∀ᶠ T : ℝ in atTop,
    ∀ v : ℝ≥0, (v:ℝ) = c*T → ∃ g : (minpoly ℚ (θ:K)).Gal,
      placeIntervalFamily (minpoly ℚ (θ:K)) g v T κ r b β w C := by
  let P := minpoly ℚ (θ:K)
  let D := (Module.finrank ℚ K : ℝ) * Fintype.card P.Gal
  have hD : 0 < D := mul_pos (Nat.cast_pos.mpr Module.finrank_pos)
    (Nat.cast_pos.mpr Fintype.card_pos)
  obtain ⟨c₁,hc₁,h₁⟩ := channel_positive_blocks hr.2 hκ.2 hx hβ hβ' hD h
  obtain ⟨c₂,hc₂,h₂⟩ := placeWindow_marked_selection θ he hd hr.1 hr.2 hb.le
  refine ⟨min c₁ c₂,lt_min hc₁ hc₂,?_⟩
  intro c hc hcc
  obtain ⟨L,η,hL,hη,hblocks⟩ := h₁ c hc (le_min_iff.mp hcc).1
  obtain ⟨B,hB,hmarks⟩ := h₂ c hc (le_min_iff.mp hcc).2
  obtain ⟨w,C,hw,hC,hgrid⟩ := spaced_grid_budget hκ.1 hL hη hB
  refine ⟨w,C,hw,hC,?_⟩
  filter_upwards [hblocks,hmarks,hgrid,eventually_ge_atTop 0] with T ht hm hg hT
  intro v hv
  obtain ⟨M,hM,hsel⟩ := hm v _ hv (Real.exp_pos (-β*T)).le
  let Q := fun Y => ∃ m : Bool, D * (Real.exp (-β*T) + 4 * Real.exp (-T)) <
    channelExcess K m v b Y (r*T)
  obtain ⟨U,hu,hU,hs,hclear⟩ := hg (T-κ*T) M Q hM (fun y hy hy' =>
    ht v hv y hy (by linarith only [hy']))
  let good := fun (g : P.Gal) (x : ℝ) => T-κ*T ≤ x ∧ x+w ≤ T ∧
    ∀ Y ∈ Set.Icc x (x+w), ∀ R ∈ Set.Icc (r*T) (T/4),
      Real.exp (-β*T) < placeWindowExcess P g v b Y R
  have hall : ∀ x ∈ U, ∃ g : P.Gal, good g x := by
    intro x hx'
    obtain ⟨hl,hu',⟨m,hq⟩,hm'⟩ := hclear x hx'
    have ha : T/2 ≤ x := by linarith only [hl,mul_le_mul_of_nonneg_right hκ.2 hT]
    have htop : x+w ≤ T := by linarith only [hu']
    obtain ⟨g,hg'⟩ := hsel x (x+w) ha (le_add_of_nonneg_right hw.le)
      (by linarith only [htop,hT]) hm' m hq
    exact ⟨g,hl,htop,hg'⟩
  obtain ⟨g,S,hS,hsize,hgood⟩ := common_interval_witness U good hall
  refine ⟨g,S,hu.trans ?_,(Nat.cast_le.mpr (card_le_card hS)).trans hU,hs.subset hS,hgood⟩
  exact_mod_cast hsize

end FormalDerivativeRiemann.Dedekind
