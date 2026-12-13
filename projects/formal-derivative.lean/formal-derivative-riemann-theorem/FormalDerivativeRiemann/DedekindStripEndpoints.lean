import FormalDerivativeRiemann.DedekindIdealDilation
import FormalDerivativeRiemann.DedekindFrobPairRich
import FormalDerivativeRiemann.DedekindRationalTheta

/-! Keep the original zero or its reflection. The rational alternative in
the prime estimates may involve a different zero. -/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K : Type*} [Field K] [NumberField K] {ρ : ℂ}

/-- The right-hand representative has exactly the same distance from the line. -/
theorem right_of_strip_zero
    (href : continuedZeta K (1 - ρ) = 0 ↔ continuedZeta K ρ = 0)
    (hz : continuedZeta K ρ = 0) (hp : 0 < ρ.re) (ht : ρ.re < 1) (hoff : ρ.re ≠ 1/2) :
    ∃ σ : ℂ, (σ = ρ ∨ σ = 1 - ρ) ∧ σ.re = max ρ.re (1 - ρ.re) ∧
      continuedZeta K σ = 0 ∧ 1/2 < σ.re ∧ σ.re < 1 := by
  rcases lt_or_gt_of_ne hoff with h | h
  · refine ⟨1 - ρ, Or.inr rfl, ?_, href.mpr hz, ?_, ?_⟩
    · rw [sub_re, one_re, max_eq_right (by linarith : ρ.re ≤ 1 - ρ.re)]
    · rw [sub_re, one_re]; linarith
    · rw [sub_re, one_re]; linarith
  · exact ⟨ρ, Or.inl rfl, (max_eq_left (by linarith : 1 - ρ.re ≤ ρ.re)).symm, hz, h, ht⟩

theorem pair_rich_primes_of_strip_zero
    (href : continuedZeta K (1 - ρ) = 0 ↔ continuedZeta K ρ = 0)
    (hz : continuedZeta K ρ = 0) (hp : 0 < ρ.re) (ht : ρ.re < 1) (hoff : ρ.re ≠ 1/2) :
    (∃ σ : ℂ, (σ = ρ ∨ σ = 1 - ρ) ∧ σ.re = max ρ.re (1 - ρ.re) ∧
      continuedZeta K σ = 0 ∧ hasPairRichPrimes K σ) ∨
    ∃ τ : ℂ, continuedZeta ℚ τ = 0 ∧ 1/2 < τ.re ∧ τ.re < 1 ∧ hasPairRichPrimes ℚ τ := by
  obtain ⟨σ,he,hm,hs,hl,hu⟩ := right_of_strip_zero href hz hp ht hoff
  exact (pair_rich_primes_of_right_zero hs hl hu).imp_left fun h => ⟨σ,he,hm,hs,h⟩

theorem rational_pairs_of_strip_zero (hz : continuedZeta ℚ ρ = 0)
    (hp : 0 < ρ.re) (ht : ρ.re < 1) (hoff : ρ.re ≠ 1/2) :
    ∃ σ : ℂ, continuedZeta ℚ σ = 0 ∧ 1/2 < σ.re ∧ σ.re < 1 ∧ hasPairRichPrimes ℚ σ := by
  obtain ⟨σ,_,_,hs,hl,hu⟩ := right_of_strip_zero (rational_ideal_reflection hp ht) hz hp ht hoff
  exact (pair_rich_primes_of_right_zero hs hl hu).elim (fun h => ⟨σ,hs,hl,hu,h⟩) id

theorem strip_line_of_idealDilation_capacity (P : WeakFEPair ℂ) (f : ℝ → ℂ)
    (hd : P.symm = P) (he : P.ε = 1)
    (hexp : ∀ t : ℝ, 0 < t → P.f t - P.f₀ = idealDilation K f (t ^ P.k))
    (hf : ∃ᶠ x : ℝ in 𝓝[>] 2, HasMellin f (x : ℂ) (completionFactor K x))
    (hc : sparseEndpointCapacity K) (hQ : sparseEndpointCapacity ℚ)
    (hz : continuedZeta K ρ = 0) (hp : 0 < ρ.re) (ht : ρ.re < 1) : ρ.re = 1/2 := by
  by_contra hoff
  have href := (matches_of_idealDilation K P f hexp hf).zero_iff
    (inv_ne_zero (ofReal_ne_zero.mpr P.hk.ne')) hd he hp ht
  obtain ⟨_,_,_,hs,hl,hu⟩ := right_of_strip_zero href hz hp ht hoff
  exact no_right_zero_of_sparse_endpoint_capacity hc hQ hl hu hs

end FormalDerivativeRiemann.Dedekind
