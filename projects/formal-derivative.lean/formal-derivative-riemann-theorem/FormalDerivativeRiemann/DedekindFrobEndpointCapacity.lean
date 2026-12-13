import FormalDerivativeRiemann.DedekindFrobEndpointScales

/-! It suffices to control one fixed ratio at arbitrarily late log-scale
neighborhoods. All cyclic generator weights must obey the bound together. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology Finset Polynomial FormalDerivativeElementary
open scoped Classical
attribute [local instance] complexSplitLift splittingLiftField
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- A one-sided test. The exponent may approach 1/2 along a subsequence;
neither every cutoff nor a uniform neighborhood width is required. -/
def primeEndpointCapacity (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ θ : 𝓞 K, 0 < θ.exponent → (minpoly ℚ (θ:K)).natDegree = Module.finrank ℚ K →
  ∀ a : ℝ, 0 < a → a < 1/2 →
    ∃ q α δ : ℝ, 1 < q ∧ a < α ∧ α < 1/2 ∧ 0 < δ ∧
      ∃ᶠ T : ℝ in atTop, ∀ (g : (minpoly ℚ (θ:K)).Gal) (p : ℕ), p.Prime →
        (1-δ)*T ≤ Real.log p → Real.log p ≤ (1+δ)*T →
        primeEndpointSum g q p ≤ Real.log q / Fintype.card (minpoly ℚ (θ:K)).Gal + (p:ℝ) ^ (-α)

variable {K : Type*} [Field K] [NumberField K] {ρ : ℂ}

theorem primeEndpointCapacity.excludes (hc : primeEndpointCapacity K)
    (hlo : 1/2 < ρ.re) (hhi : ρ.re < 1) : ¬ hasPrimeEndpointExcess K ρ := by
  rintro ⟨θ,he,hd,h⟩
  obtain ⟨q,α,δ,hq,ha,ha',hδ,hf⟩ := hc θ he hd (1-ρ.re)
    (sub_pos.mpr hhi) (by linarith only [hlo])
  obtain ⟨T,hupper,g,p,hl,hu,hp,hstrict⟩ :=
    (hf.and_eventually (h q hq α ⟨ha,ha'⟩ δ hδ)).exists
  exact hstrict.not_ge (hupper g p hp hl hu)

theorem no_right_zero_of_endpoint_capacity (hc : primeEndpointCapacity K)
    (hQ : primeEndpointCapacity ℚ) (hlo : 1/2 < ρ.re) (hhi : ρ.re < 1) :
    continuedZeta K ρ ≠ 0 := by
  intro hz
  rcases prime_endpoint_excess_of_right_zero hz hlo hhi with h | ⟨σ,_,hl,hu,h⟩
  · exact hc.excludes hlo hhi h
  · exact hQ.excludes hl hu h

end FormalDerivativeRiemann.Dedekind
