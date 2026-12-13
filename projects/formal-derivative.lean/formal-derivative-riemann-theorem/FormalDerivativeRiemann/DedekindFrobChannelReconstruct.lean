import FormalDerivativeRiemann.DedekindFrobChannelMultiplicity

/-! Deduct the correct main term for each automorphism and reassemble both late prime-count channels exactly. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset Polynomial FormalDerivativeElementary

open scoped Classical
attribute [local instance] FormalDerivativeElementary.complexSplitLift
  FormalDerivativeElementary.splittingLiftField

variable {K : Type*} [Field K] [NumberField K]

open scoped NNReal

theorem channelWeight_eq (θ : 𝓞 K) (he : 0 < θ.exponent)
    (hd : (minpoly ℚ (θ:K)).natDegree = Module.finrank ℚ K)
    (m : Bool) {p : ℕ} (hp : p.Prime) (ht : frobThreshold θ < p) :
    (∑ g : (minpoly ℚ (θ:K)).Gal, (channelMultiplicity (minpoly ℚ (θ:K)) m g : ℝ) *
      placeLogWeight g p) =
    (primeChannel K m p : ℝ) * Real.log p * ((p:ℝ)-1)/(p:ℝ)^2 := by
  let P := minpoly ℚ (θ:K)
  let _ : Fact p.Prime := ⟨hp⟩
  have hi := minpoly.irreducible (IsIntegral.of_finite ℚ (θ:K))
  have hm := minpoly.monic (IsIntegral.of_finite ℤ θ)
  have hP := integer_minpoly_map θ
  have hsum := rootPlaceMass_sum hm hP hi (p := p) (max_lt_iff.mp ht).2
  obtain ⟨g,_,hfix,hc⟩ := frobClass_at_prime θ he hp ht
  let W := (primeChannel K m p : ℝ) * Real.log p * ((p:ℝ)-1)/(p:ℝ)^2
  have hh (t : P.Gal) : (channelMultiplicity P m t : ℝ) * placeLogWeight t p =
      W * rationalPlaceMass P.SplittingField p t := by
    unfold placeLogWeight placePrimeMass
    rw [dite_eq_left hp]
    by_cases hf : IsRootFrobenius P p t
    · have heq : permutationMultiplicity P t = linearMultiplicity K p := by
        unfold permutationMultiplicity
        rw [← (hc (ConjClasses.mk t)).mp ⟨t,hf,rfl⟩]
        exact hfix
      have ha : P.natDegree = Module.finrank ℚ K := hd
      unfold W channelMultiplicity primeChannel
      rw [heq,ha]
      ring
    · rw [rootPlaceMass_zero hf]
      ring
  rw [sum_congr rfl (fun t _ => hh t)]
  exact (Finset.mul_sum (Finset.univ : Finset P.Gal)
    (fun t : P.Gal => rationalPlaceMass P.SplittingField p t) W).symm.trans
    (by rw [hsum,mul_one])

noncomputable def placeWindowExcess (P : ℚ[X]) (g : P.Gal) (v : ℝ≥0) (b Y R : ℝ) : ℝ :=
  (∑ p ∈ logBandPrimes Y R, movingPlaceTerm g v b Y p) - b / Fintype.card P.Gal

theorem channelExcess_reconstruct (θ : 𝓞 K) (he : 0 < θ.exponent)
    (hd : (minpoly ℚ (θ:K)).natDegree = Module.finrank ℚ K)
    (m : Bool) (v : ℝ≥0) (b Y R : ℝ)
    (hl : ∀ p ∈ logBandPrimes Y R, frobThreshold θ < p) :
    channelExcess K m v b Y R =
      ∑ g : (minpoly ℚ (θ:K)).Gal, (channelMultiplicity (minpoly ℚ (θ:K)) m g : ℝ) *
        placeWindowExcess (minpoly ℚ (θ:K)) g v b Y R := by
  have hi := minpoly.irreducible (IsIntegral.of_finite ℚ (θ:K))
  unfold channelExcess placeWindowExcess
  conv_rhs =>
    arg 2
    ext g
    rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  congr 1
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← channelWeight_eq θ he hd m (mem_logBandPrimes.mp hp).1 (hl p hp),
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
  · rw [← Finset.sum_mul,channelMultiplicity_sum hi m,hd,mul_assoc,
      mul_div_cancel₀ _ (by exact_mod_cast Fintype.card_pos.ne' :
        (Fintype.card (minpoly ℚ (θ:K)).Gal : ℝ) ≠ 0)]

end FormalDerivativeRiemann.Dedekind
