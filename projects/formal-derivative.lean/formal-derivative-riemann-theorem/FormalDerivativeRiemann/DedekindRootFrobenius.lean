import FormalDerivativeRiemann.DedekindRootPrimeExcess
import FormalDerivativeElementary.RootFrobeniusLift

/-! The root count forced by a zero occurs at actual arithmetic places and has positive Galois mass. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset Polynomial FormalDerivativeElementary

local instance complexSplitLift (P : ℚ[X]) : Fact ((P.map (algebraMap ℚ ℂ)).Splits) :=
  ⟨IsAlgClosed.splits _⟩
local instance splittingLiftField (P : ℚ[X]) : NumberField P.SplittingField :=
  NumberField.of_module_finite ℚ _

variable {K : Type*} [Field K] [NumberField K]

theorem integer_minpoly_map (θ : 𝓞 K) :
    (minpoly ℤ θ).map (algebraMap ℤ ℚ) = minpoly ℚ (θ:K) := by
  have heq : minpoly ℤ (θ : K) = minpoly ℤ θ :=
    minpoly.algebraMap_eq (A := ℤ) (B := 𝓞 K) (B' := K)
      (FaithfulSMul.algebraMap_injective _ _) θ
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ θ.isIntegral_coe, heq]

theorem rootFrobeniusBand_of_zero (θ : 𝓞 K) (he : 0 < θ.exponent)
    (hd : (minpoly ℚ (θ:K)).natDegree = Module.finrank ℚ K)
    {ρ : ℂ} (hz : continuedZeta K ρ = 0) (hlo : 1/2 < ρ.re) (hlt : ρ.re < 1) :
    ∃ k : ℕ, k ≤ Module.finrank ℚ K ∧
      0 < galoisRootShare (minpoly ℚ (θ:K)) k ∧
      (∀ N : ℕ, ∃ p : ℕ, p.Prime ∧ N < p ∧ residueRootCount (minpoly ℤ θ) p = k ∧
        ∃ g : (minpoly ℚ (θ:K)).Gal, IsRootFrobenius (minpoly ℚ (θ:K)) p g ∧
          Nat.card (MulAction.fixedBy ((minpoly ℚ (θ:K)).rootSet ℂ) g) = k) ∧
      ∀ a b c : ℝ, 1/2 < a → a < b → b < c → c < ρ.re →
        bandChain (polynomialRootBand θ k) a b c := by
  obtain ⟨k,hk,hpr,hw⟩ := polynomialRootBand_of_zero θ he hd hz hlo hlt
  have hm := minpoly.monic (IsIntegral.of_finite ℤ θ)
  have hi := minpoly.irreducible (IsIntegral.of_finite ℚ (θ:K))
  have hP := integer_minpoly_map θ
  have ht (N : ℕ) : ∃ p : ℕ, p.Prime ∧ N < p ∧ residueRootCount (minpoly ℤ θ) p = k ∧
      ∃ g : (minpoly ℚ (θ:K)).Gal, IsRootFrobenius (minpoly ℚ (θ:K)) p g ∧
        Nat.card (MulAction.fixedBy ((minpoly ℚ (θ:K)).rootSet ℂ) g) = k := by
    obtain ⟨p,hp,hn,hr⟩ := hpr (max N (separationNorm (integralConjugate hm hP)))
    let _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨g,hg⟩ := rootFrobenius_exists hi p
    exact ⟨p,hp,(max_lt_iff.mp hn).1,hr,g,hg,
      (rootFrobenius_count hm hP hi (max_lt_iff.mp hn).2 hg).symm.trans hr⟩
  obtain ⟨_,_,_,_,g,_,hfix⟩ := ht 0
  exact ⟨k,hk,hfix ▸ galoisRootShare_pos g,ht,hw⟩

end FormalDerivativeRiemann.Dedekind
