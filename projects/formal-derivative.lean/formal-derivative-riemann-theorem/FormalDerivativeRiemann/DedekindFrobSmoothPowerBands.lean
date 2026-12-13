import FormalDerivativeRiemann.DedekindFrobPowerRecurrence
import FormalDerivativeRiemann.DedekindFrobSmoothPrimeBand

/-! From an arbitrary right-hand zero to smooth prime excess at arbitrarily large integer powers. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset Polynomial FormalDerivativeElementary

open scoped Classical
attribute [local instance] FormalDerivativeElementary.complexSplitLift
  FormalDerivativeElementary.splittingLiftField

variable {K : Type*} [Field K] [NumberField K]

/-- The generator precedes the choice of exponent and base; the automorphism,
width and count bound precede the unbounded sequence of integer powers. -/
def hasSmoothPowerBands (K : Type*) [Field K] [NumberField K] : Prop :=
  ∃ θ : 𝓞 K, 0 < θ.exponent ∧ (minpoly ℚ (θ:K)).natDegree = Module.finrank ℚ K ∧
    ∀ᶠ J : ℕ in atTop, ∀ q : ℕ, 1 < q →
    ∃ (g : (minpoly ℚ (θ:K)).Gal) (w C : ℝ), 0 < w ∧ 0 < C ∧
      (∀ p : ℕ, p.Prime → placeLogWeight g p ∈ Set.Icc 0 (Real.log p / p)) ∧
      ∃ᶠ B : ℕ in atTop, 2 ≤ B ∧ (∃ n : ℕ, B = q^n ∧ B^J = q^(n*J)) ∧
        ∃ U : Finset ℝ, Real.log (B^J : ℕ) ≤
            Fintype.card (minpoly ℚ (θ:K)).Gal * (U.card:ℝ) ∧
          (U.card:ℝ) ≤ C * Real.log (B^J : ℕ) ∧ spacedStarts U w ∧
          (∀ u ∈ U, 0 ≤ u ∧ u+w ≤ Real.log B) ∧
          smoothPrimeBand (placeLogWeight g) (Fintype.card (minpoly ℚ (θ:K)).Gal) q B (B^J) U w

theorem hasSmoothPowerBands_of_recurring {z : ℂ} (hz : -z.re < 1/2)
    (h : fieldRecurringIntervals K z) : hasSmoothPowerBands K := by
  obtain ⟨θ,he,hd,hr⟩ := h
  refine ⟨θ,he,hd,?_⟩
  filter_upwards [recurring_dilation_excess hz hr] with J hJ
  intro q hq
  obtain ⟨g,w,C,hw,hC,hf⟩ := hJ q hq
  refine ⟨g,w,C,hw,hC,fun p hp => ⟨(placeLogWeight_mem g p).1,
    placeLogWeight_le_log_div g hp⟩,?_⟩
  have hpow : Tendsto (fun n : ℕ => q^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hq
  intro hbad
  obtain ⟨n,⟨hB,v,hv,hband⟩,hno⟩ := (hf.and_eventually (hpow.eventually hbad)).exists
  exact hno ⟨hB,⟨n,rfl,(pow_mul q n J).symm⟩,smoothPrimeBand_of_dilation hq hB hv hband⟩

theorem smooth_power_bands_of_right_zero {ρ : ℂ} (hz : continuedZeta K ρ = 0)
    (hlo : 1/2 < ρ.re) (hhi : ρ.re < 1) :
    hasSmoothPowerBands K ∨
    ∃ σ : ℂ, continuedZeta ℚ σ = 0 ∧ 1/2 < σ.re ∧ σ.re < 1 ∧ hasSmoothPowerBands ℚ := by
  rcases recurring_intervals_of_right_zero hz hlo hhi with h | ⟨σ,hs,hl,hu,h⟩
  · exact Or.inl (hasSmoothPowerBands_of_recurring (by rw [sub_re,one_re]; linarith) h)
  · exact Or.inr ⟨σ,hs,hl,hu,
      hasSmoothPowerBands_of_recurring (by rw [sub_re,one_re]; linarith) h⟩

end FormalDerivativeRiemann.Dedekind
