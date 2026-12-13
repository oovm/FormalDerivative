import FormalDerivativeRiemann.DedekindFrobWindowPolyMoving

/-! Both root-count channels have nonnegative integral coefficients with the exact Burnside normalization. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset Polynomial FormalDerivativeElementary

open scoped Classical
attribute [local instance] FormalDerivativeElementary.complexSplitLift
  FormalDerivativeElementary.splittingLiftField

variable {K : Type*} [Field K] [NumberField K]

noncomputable def channelMultiplicity (P : ℚ[X]) (m : Bool) (g : P.Gal) : ℕ :=
  if m then P.natDegree - permutationMultiplicity P g else permutationMultiplicity P g

theorem permutationMultiplicity_le {P : ℚ[X]} (hi : Irreducible P) (g : P.Gal) :
    permutationMultiplicity P g ≤ P.natDegree := by
  have hc := card_rootSet_eq_natDegree hi.separable (IsAlgClosed.splits (P.map (algebraMap ℚ ℂ)))
  rw [permutationMultiplicity,classFixedCount_mk,Nat.card_eq_fintype_card,← hc]
  exact Fintype.card_le_of_injective _ (Subtype.val_injective :
    Function.Injective (Subtype.val : MulAction.fixedBy (P.rootSet ℂ) g → P.rootSet ℂ))

theorem permutationMultiplicity_sum {P : ℚ[X]} (hi : Irreducible P) :
    ∑ g : P.Gal, (permutationMultiplicity P g : ℝ) = Fintype.card P.Gal := by
  have hc := card_rootSet_eq_natDegree hi.separable (IsAlgClosed.splits (P.map (algebraMap ℚ ℂ)))
  have h := (galoisRootShare_moments hi).2
  rw [← hc] at h
  unfold galoisRootShare at h
  rw [fixedPointShare_sum] at h
  have hp : (Fintype.card P.Gal : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simpa only [permutationMultiplicity,classFixedCount_mk,← Nat.card_eq_fintype_card,one_mul] using
    (div_eq_iff hp).mp h

theorem channelMultiplicity_sum {P : ℚ[X]} (hi : Irreducible P) (m : Bool) :
    ∑ g : P.Gal, (channelMultiplicity P m g : ℝ) =
      (if m then (P.natDegree:ℝ)-1 else 1) * Fintype.card P.Gal := by
  cases m
  · simpa [channelMultiplicity] using permutationMultiplicity_sum hi
  simp only [channelMultiplicity,ite_true,Nat.cast_sub (permutationMultiplicity_le hi _),
    Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
    permutationMultiplicity_sum hi]
  ring

end FormalDerivativeRiemann.Dedekind
