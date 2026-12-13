import FormalDerivativeRiemann.DedekindFrobPowerChoice

/-! Preserve recurrent Frobenius witnesses and the field of the zero when rounding every large power scale. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset Polynomial FormalDerivativeElementary

open scoped Classical
attribute [local instance] FormalDerivativeElementary.complexSplitLift
  FormalDerivativeElementary.splittingLiftField

variable {K : Type*} [Field K] [NumberField K]

/-- The same integral generator works for all large exponents. The lift
assignment may vary with the scale but is fixed across the entire dilation band. -/
def hasTrimmedPowerBands (K : Type*) [Field K] [NumberField K] : Prop :=
  ∃ θ : 𝓞 K, 0 < θ.exponent ∧ (minpoly ℚ (θ:K)).natDegree = Module.finrank ℚ K ∧
    ∀ᶠ J : ℕ in atTop, 101 ≤ J ∧ ∀ q : ℕ, 1 < q →
    ∃ (g : (minpoly ℚ (θ:K)).Gal) (w C : ℝ), 0 < w ∧ 0 < C ∧
      (∀ p : ℕ, p.Prime → placeLogWeight g p ∈ Set.Icc 0 (Real.log p / p)) ∧
      ∃ᶠ B : ℕ in atTop, 1000*(J+1) ≤ B ∧ ∃ n : ℕ, 0 < n ∧ B = q^n ∧ B^J = q^(n*J) ∧
        ∃ U : Finset ℝ, Real.log (B^J : ℕ) ≤
            Fintype.card (minpoly ℚ (θ:K)).Gal * (U.card:ℝ) ∧
          (U.card:ℝ) ≤ C * Real.log (B^J : ℕ) ∧ spacedStarts U w ∧
          (∀ u ∈ U, 0 ≤ u ∧ u+w ≤ Real.log B) ∧
          trimmedPowerBand (placeLogWeight g) (Fintype.card (minpoly ℚ (θ:K)).Gal) q n B (B^J) U w

theorem hasSmoothPowerBands.to_trimmed (h : hasSmoothPowerBands K) : hasTrimmedPowerBands K := by
  obtain ⟨θ,he,hd,h⟩ := h
  refine ⟨θ,he,hd,?_⟩
  filter_upwards [h,eventually_ge_atTop 101] with J hh hJ
  refine ⟨hJ,?_⟩
  intro q hq
  obtain ⟨g,w,C,hw,hC,hω,hf⟩ := hh q hq
  refine ⟨g,w,C,hw,hC,hω,?_⟩
  apply (hf.and_eventually (eventually_ge_atTop (1000*(J+1)))).mono
  rintro B ⟨⟨h2,⟨n,hB,hpow⟩,U,hl,hu,hsp,hbounds,hs⟩,hb⟩
  have hn : 0 < n := by
    by_contra! hzero
    rw [hB,Nat.eq_zero_of_le_zero hzero,pow_zero] at h2
    omega
  exact ⟨hb,n,hn,hB,hpow,U,hl,hu,hsp,hbounds,
    hs.to_trimmed_power hbounds hω hq hn hB rfl hJ hb⟩

theorem trimmed_power_bands_of_right_zero {ρ : ℂ} (hz : continuedZeta K ρ = 0)
    (hlo : 1/2 < ρ.re) (hhi : ρ.re < 1) :
    hasTrimmedPowerBands K ∨
    ∃ σ : ℂ, continuedZeta ℚ σ = 0 ∧ 1/2 < σ.re ∧ σ.re < 1 ∧ hasTrimmedPowerBands ℚ := by
  rcases smooth_power_bands_of_right_zero hz hlo hhi with h | ⟨σ,hs,hl,hu,h⟩
  · exact Or.inl h.to_trimmed
  · exact Or.inr ⟨σ,hs,hl,hu,h.to_trimmed⟩

end FormalDerivativeRiemann.Dedekind
