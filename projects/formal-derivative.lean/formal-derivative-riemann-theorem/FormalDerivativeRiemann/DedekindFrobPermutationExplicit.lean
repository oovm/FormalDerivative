import FormalDerivativeRiemann.DedekindFrobPermutationLineShift

/-! A finite prime explicit formula with a fixed set of shifted zeros and an undiluted left-edge exponent. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset Polynomial FormalDerivativeElementary

open scoped Classical
attribute [local instance] FormalDerivativeElementary.complexSplitLift
  FormalDerivativeElementary.splittingLiftField

variable {K : Type*} [Field K] [NumberField K]

open scoped NNReal Real

theorem permutation_explicit_formula (θ : 𝓞 K) (he : 0 < θ.exponent) {r b σ a : ℝ}
    (hr : 0 < r) (hb : 0 < b) (hs : 0 < σ) (ha : -(1/2) < a) (ha' : a < 0) (H₀ : ℝ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∃ l ∈ Set.Ioo (-(1/2)) a, ∃ H > max H₀ 0, ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧
      ∃ S : Finset ℂ, (∀ z, z ∈ S ↔ z ∈ (Set.Icc l σ ×ℂ Set.Icc (-H) H) ∩ shiftedZetaPoles K) ∧
      ∀ᶠ T : ℝ in atTop, ∀ (v : ℝ≥0) (u R : ℝ), (v:ℝ) = c*T → |u| ≤ T → r*T ≤ R →
        ‖(permutationWindow (minpoly ℚ (θ:K)) v b (T-u) R : ℂ) -
          ∑ z ∈ S, permutationResidue K v b (T-u) z‖ ≤
            B * Real.exp (-T) + C * Real.exp (c*T*l^2/2 + l*(T-u)) := by
  obtain ⟨c₀,hc₀,hbox⟩ := permutation_fixed_box θ he hr hb hs ha ha' H₀
  refine ⟨c₀,hc₀,?_⟩
  intro c hc hc'
  obtain ⟨l,hl,H,hH,D,hD,hf,hreg,hcmp⟩ := hbox c hc hc'
  have hH' := (le_max_right _ _).trans hH.le
  have hls := (hl.2.trans (ha'.trans hs)).le
  obtain ⟨E,hE,hleft⟩ := permutation_left_exact θ b l H fun z hz =>
    hreg 0 0 z hz.ge (.inl hz)
  let M := permutationMass (minpoly ℚ (θ:K))
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hw := sub_nonneg.mpr hls
  refine ⟨l,hl,H,hH,2*M + (2*π)⁻¹ * (2*(σ-l)*D),(2*π)⁻¹ * (2*H*E),
    by positivity,by positivity,hf.toFinset,fun _ => hf.mem_toFinset,?_⟩
  filter_upwards [hcmp] with T hT
  intro v u R hv hu hR
  obtain ⟨hprime,hedge⟩ := hT v u R hv hu hR
  have htop : ∀ y : ℝ, |y| = H → ∀ x ∈ Set.Icc l σ,
      ‖permutationKernel θ v b (T-u) (verticalPoint x y)‖ ≤ D * Real.exp (-T) := by
    intro y hy x hx
    have hi : |(verticalPoint x y).im| = H := by simpa using hy
    exact (hedge _ (by simpa using hx : (verticalPoint x y).re ∈ Set.Icc l σ) hi.le).2 hi
  have hline := permutationLine_residue_error θ v hb (T-u) hl.1 hls hH' hf
    (hreg v (T-u)) (hleft v (T-u)) htop
  rw [hv] at hline
  refine (norm_sub_le_norm_sub_add_norm_sub _ (permutationLine θ v b σ (T-u) H) _).trans
    ((add_le_add hprime hline).trans_eq ?_)
  unfold M
  ring

end FormalDerivativeRiemann.Dedekind
