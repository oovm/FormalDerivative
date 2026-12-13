import FormalDerivativeRiemann.DedekindRootFrobenius
import FormalDerivativeElementary.RootFrobeniusConjugacy

/-! Membership means an actual lift exists. Beyond the separation bound every lift determines the same class. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset Polynomial FormalDerivativeElementary

open scoped Classical
attribute [local instance] FormalDerivativeElementary.complexSplitLift
  FormalDerivativeElementary.splittingLiftField

variable {K : Type*} [Field K] [NumberField K]

def inFrobClass (P : ℚ[X]) (C : ConjClasses P.Gal) (p : ℕ) : Prop :=
  ∃ g : P.Gal, IsRootFrobenius P p g ∧ ConjClasses.mk g = C

noncomputable def frobThreshold (θ : 𝓞 K) : ℕ :=
  max θ.exponent (separationNorm (integralConjugate
    (minpoly.monic (IsIntegral.of_finite ℤ θ)) (integer_minpoly_map θ)))

theorem frobClass_at_prime (θ : 𝓞 K) (he : 0 < θ.exponent) {p : ℕ} (hp : p.Prime) (ht : frobThreshold θ < p) :
    ∃ g : (minpoly ℚ (θ:K)).Gal, IsRootFrobenius (minpoly ℚ (θ:K)) p g ∧
      classFixedCount ((minpoly ℚ (θ:K)).rootSet ℂ) (ConjClasses.mk g) = linearMultiplicity K p ∧
      ∀ C, inFrobClass (minpoly ℚ (θ:K)) C p ↔ ConjClasses.mk g = C := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hi := minpoly.irreducible (IsIntegral.of_finite ℚ (θ:K))
  have hm := minpoly.monic (IsIntegral.of_finite ℤ θ)
  have hP := integer_minpoly_map θ
  obtain ⟨g,hg⟩ := rootFrobenius_exists hi p
  obtain ⟨hidx,hsep⟩ := max_lt_iff.mp ht
  refine ⟨g,hg,?_,fun C => ⟨?_,fun h => ⟨g,hg,h⟩⟩⟩
  · have hnd : ¬ p ∣ θ.exponent := fun h => hidx.not_ge (Nat.le_of_dvd he h)
    rw [classFixedCount_mk,linearMultiplicity_eq_root_count θ hp hnd]
    exact (rootFrobenius_count hm hP hi hsep hg).symm
  · rintro ⟨g',hg',rfl⟩
    exact ConjClasses.mk_eq_mk_iff_isConj.mpr (rootFrobenius_isConj hm hP hi hsep hg hg')

end FormalDerivativeRiemann.Dedekind
