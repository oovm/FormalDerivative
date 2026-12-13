import FormalDerivativeRiemann.DedekindFrobPairExcess

/-! The same Frobenius weight forces many prime endpoints where even
a partition chosen after the endpoint has a signed off-diagonal excess. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Filter Topology Finset Polynomial FormalDerivativeElementary
open scoped Classical
attribute [local instance] complexSplitLift splittingLiftField
set_option autoImplicit false
set_option maxHeartbeats 1200000


variable {P : ℚ[X]} {γ η : ℝ}

/-- This predicate tests only the cross terms. It does not assume an
endpoint discrepancy, and does not count the squares on the diagonal. -/
def pairRich (P : ℚ[X]) (g : P.Gal) (γ η : ℝ) (k : ℕ) : Prop :=
  ∀ c : ℕ → ℕ, (((dyadicCells k).image c).card : ℝ) ≤ (k:ℝ)^η →
    (k:ℝ)^(-2*γ)/2 < ((dyadicCells k).image c).card *
      withinFiberPairs (dyadicCells k) (centeredCell P g) c

noncomputable def pairRichPrimes (P : ℚ[X]) (g : P.Gal) (γ η : ℝ) (p : ℕ) : Finset ℕ :=
  (dyadicCells p).filter fun k =>
    k.Prime ∧ 0 < generatorLogWeight g k ∧ pairRich P g γ η k

theorem excessPrimeSet_subset_pairRich (hη : η < 1-2*γ) :
    ∀ᶠ p : ℕ in atTop, ∀ g : P.Gal,
      excessPrimeSet P g 2 γ p ⊆ pairRichPrimes P g γ η p := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (endpointExcess.pairs_uniform (P := P) (κ := ℕ) hη)
  filter_upwards [eventually_ge_atTop (2*N+1)] with p hp
  intro g k hk
  obtain ⟨hm,he,hw⟩ := mem_filter.mp hk
  have hk' : k ∈ dyadicCells p := by rw [dyadicCells_eq (by omega : 0 < p)]; exact hm
  have hlo := (mem_dyadicCells.mp hk').1
  have hn : N ≤ k := by omega
  refine mem_filter.mpr ⟨hk',he.1,hw,?_⟩
  intro c hc
  have ht := hN k hn g he c
  have heq : (fun a b : ℕ => Classical.propDecidable (a = b) : DecidableEq ℕ) =
      instDecidableEqNat := Subsingleton.elim _ _
  rw [heq] at ht
  exact ht hc

variable {K : Type*} [Field K] [NumberField K] {ρ : ℂ}

/-- The group can depend on γ and b. The same group works for all
admissible partition exponents η, with thresholds depending on η. -/
def hasPairRichPrimes (K : Type*) [Field K] [NumberField K] (ρ : ℂ) : Prop :=
  ∃ θ : 𝓞 K, 0 < θ.exponent ∧ (minpoly ℚ (θ:K)).natDegree = Module.finrank ℚ K ∧
    ∀ γ ∈ Set.Ioo (1-ρ.re) (1/2), ∀ b ∈ Set.Ioo (1/2) ρ.re,
      ∃ g : (minpoly ℚ (θ:K)).Gal, ∀ η : ℝ, η < 1-2*γ →
        ∃ᶠ p : ℕ in atTop, p.Prime ∧
          (p:ℝ)^b < (pairRichPrimes (minpoly ℚ (θ:K)) g γ η p).card

theorem hasManyPrimeEndpoints.pair_rich (h : hasManyPrimeEndpoints K ρ) :
    hasPairRichPrimes K ρ := by
  obtain ⟨θ,he,hd,hθ⟩ := h
  refine ⟨θ,he,hd,?_⟩
  intro γ hγ b hb
  obtain ⟨g,hg⟩ := hθ 2 (by norm_num) γ hγ b hb
  refine ⟨g,?_⟩
  intro η hη
  apply (hg.and_eventually (excessPrimeSet_subset_pairRich (P := minpoly ℚ (θ:K)) hη)).mono
  rintro p ⟨⟨hp,hc⟩,hs⟩
  exact ⟨hp,hc.trans_le (Nat.cast_le.mpr (card_le_card (hs g)))⟩

theorem pair_rich_primes_of_right_zero (hz : continuedZeta K ρ = 0)
    (hlo : 1/2 < ρ.re) (hhi : ρ.re < 1) :
    hasPairRichPrimes K ρ ∨
    ∃ σ : ℂ, continuedZeta ℚ σ = 0 ∧ 1/2 < σ.re ∧ σ.re < 1 ∧
      hasPairRichPrimes ℚ σ := by
  rcases many_prime_endpoints_of_right_zero hz hlo hhi with h | ⟨σ,hs,hl,hu,h⟩
  · exact Or.inl h.pair_rich
  · exact Or.inr ⟨σ,hs,hl,hu,h.pair_rich⟩

end FormalDerivativeRiemann.Dedekind
