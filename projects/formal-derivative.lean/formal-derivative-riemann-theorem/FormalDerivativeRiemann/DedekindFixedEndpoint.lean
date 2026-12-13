import FormalDerivativeRiemann.DedekindEndpointTransfer

/-! Only one primitive polynomial has to be tested. Rational zeros may
have a different real part; use their own exponent gap for the transfer. -/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Filter Topology Finset Polynomial FormalDerivativeElementary
open scoped Classical
attribute [local instance] complexSplitLift splittingLiftField
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {K : Type*} [Field K] [NumberField K]

def fixedEndpointCapacity (P : ℚ[X]) : Prop :=
  ∀ a : ℝ, 0 < a → a < 1/2 →
    ∃ q γ δ : ℝ, 1 < q ∧ a < γ ∧ γ < 1/2 ∧ 0 < δ ∧
      ∃ᶠ T : ℝ in atTop, ∀ (g : P.Gal) (p : ℕ), p.Prime →
        (1-δ)*T ≤ Real.log p → Real.log p ≤ (1+δ)*T →
        ((excessPrimeSet P g q γ p).card : ℝ) ≤ (p:ℝ)^(1-γ)

variable {P : ℚ[X]} {ρ : ℂ}

theorem fixedEndpointCapacity.excludes (hc : fixedEndpointCapacity P)
    (hl : 1/2 < ρ.re) (hu : ρ.re < 1)
    (h : ∀ q : ℝ, 1 < q → ∀ b ∈ Set.Ioo (1-ρ.re) (1/2),
      frequentEndpointScales P q b) : False := by
  obtain ⟨q,γ,δ,hq,hγ,hγ',hδ,hf⟩ := hc (1-ρ.re) (sub_pos.mpr hu) (by linarith)
  obtain ⟨b,hb,hb'⟩ := exists_between hγ
  have hs := (h q hq b ⟨hb,hb'.trans hγ'⟩).many_near hq hb'
    ((sub_pos.mpr hu).trans hγ) (sub_lt_sub_left hb' 1) hδ
  obtain ⟨T,hupper,g,p,hp,hl',hu',hstrict⟩ := (hf.and_eventually hs).exists
  exact hstrict.not_ge (hupper g p hp hl' hu')

variable {θ : 𝓞 K}

theorem fixedEndpointCapacity.rational_right
    (hc : fixedEndpointCapacity (minpoly ℚ (θ:K))) (he : 0 < θ.exponent)
    (hd : (minpoly ℚ (θ:K)).natDegree = Module.finrank ℚ K)
    (hl : 1/2 < ρ.re) (hu : ρ.re < 1) : continuedZeta ℚ ρ ≠ 0 := by
  intro hz
  have hn : ρ-1 ≠ 0 := sub_ne_zero.mpr (fun h => by simp [h] at hu)
  have hp : ρ-1 ∈ shiftedZetaPoles ℚ :=
    ⟨by rw [Complex.sub_re,Complex.one_re]; linarith,Or.inr (by simpa using hz)⟩
  obtain ⟨α,ha,hd',h⟩ := prime_endpoint_excess_of_run hu
    (fun _ hr _ hb => rational_channel_run hp hn hr.1 hb)
  apply hc.excludes hl hu
  intro q hq b hb
  obtain ⟨a,ha',hab⟩ := exists_between hb.1
  exact frequentEndpointScales.of_rational θ he hd ha hd' hq hab
    (h q hq a ⟨ha',hab.trans hb.2⟩)

theorem fixedEndpointCapacity.field_right
    (hc : fixedEndpointCapacity (minpoly ℚ (θ:K))) (he : 0 < θ.exponent)
    (hd : (minpoly ℚ (θ:K)).natDegree = Module.finrank ℚ K)
    (hl : 1/2 < ρ.re) (hu : ρ.re < 1) : continuedZeta K ρ ≠ 0 := by
  intro hz
  rcases positive_channel_dichotomy hz hl hu with h | ⟨w,hw,hn,_⟩
  · apply hc.excludes hl hu
    intro q hq b hb
    exact endpoint_scales_of_run θ he hd (by rw [Complex.sub_re,Complex.one_re]; linarith)
      h hq (by rw [Complex.sub_re,Complex.one_re]; linarith only [hb.1]) hb.2
  · have hz' := hw.2.resolve_left hn
    have hu' : (w+1).re < 1 := by
      by_contra! hle
      exact continuedZeta_ne_zero_of_one_le ℚ hle (by simpa using hn) hz'
    have hl' : 1/2 < (w+1).re := by
      rw [Complex.add_re,Complex.one_re]
      linarith only [hw.1]
    exact hc.rational_right he hd hl' hu' hz'

theorem fixedEndpointCapacity.strip
    (hc : fixedEndpointCapacity (minpoly ℚ (θ:K))) (he : 0 < θ.exponent)
    (hd : (minpoly ℚ (θ:K)).natDegree = Module.finrank ℚ K)
    (hz : continuedZeta K ρ = 0) (hp : 0 < ρ.re) (ht : ρ.re < 1) : ρ.re = 1/2 := by
  by_contra hoff
  obtain ⟨_,_,_,hs,hl,hu⟩ := right_of_strip_zero
    (continuedZeta_strip_zero_iff K hp ht) hz hp ht hoff
  exact hc.field_right he hd hl hu hs

theorem critical_line_of_field_capacity (hc : sparseEndpointCapacity K)
    (hz : continuedZeta K ρ = 0) (hp : 0 < ρ.re) (ht : ρ.re < 1) : ρ.re = 1/2 := by
  obtain ⟨θ,hm,_,hd,he⟩ := exists_primitive_polynomial K
  have hdeg : (minpoly ℚ (θ:K)).natDegree = Module.finrank ℚ K := by
    rw [← integer_minpoly_map θ,hm.natDegree_map,hd]
  exact fixedEndpointCapacity.strip (hc θ he hdeg) he hdeg hz hp ht

end FormalDerivativeRiemann.Dedekind
