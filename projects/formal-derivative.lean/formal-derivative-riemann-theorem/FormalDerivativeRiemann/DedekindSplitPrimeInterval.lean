import FormalDerivativeRiemann.DedekindLinearPrimeInterval
import FormalDerivativeRiemann.DedekindRootFrobenius
import FormalDerivativeElementary.RootFrobeniusConjugacy

/-! A degree-one place of the splitting field gives the identity Frobenius.
The same rational prime separates all conjugates of the original polynomial. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Polynomial Filter FormalDerivativeElementary
open scoped Classical
attribute [local instance] complexSplitLift splittingLiftField
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem auxiliary_split_of_reduction (P : ℚ[X]) {p : ℕ} (hp : p.Prime)
    (π : 𝓞 P.SplittingField →+* ZMod p) : IsRootFrobenius P p 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let Q := RingHom.ker π
  have hQ : Q.IsMaximal := RingHom.ker_isMaximal_of_surjective π (ZMod.ringHom_surjective π)
  have hu : Q.under ℤ = Ideal.span {(p : ℤ)} := by
    ext z
    rw [Ideal.mem_under, Ideal.mem_span_singleton]
    change π (algebraMap ℤ (𝓞 P.SplittingField) z) = 0 ↔ _
    rw [algebraMap_int_eq, eq_intCast, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hc : CharP (𝓞 P.SplittingField ⧸ Q) p := ringChar.of_eq (by
    rw [Ideal.ringChar_quot, Ideal.absNorm_apply, Submodule.cardQuot_apply, hu,
      Int.card_ideal_quot])
  refine ⟨Q,hQ,hu,hc,fun y => ?_⟩
  rw [← map_pow, Ideal.Quotient.eq]
  change π (_ - y ^ p) = 0
  rw [map_sub, map_pow, ZMod.pow_card, sub_eq_zero]
  congr 1
  apply Subtype.ext
  exact algebraMap_galRestrict_apply ℤ
    (1 : P.SplittingField ≃ₐ[ℚ] P.SplittingField) y

theorem split_prime_dyadic {A : ℤ[X]} {P : ℚ[X]} (hm : A.Monic)
    (hP : A.map (algebraMap ℤ ℚ) = P) (hi : Irreducible P) :
    ∀ᶠ n : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ 2*n ∧
      IsRootFrobenius P p 1 ∧ residueRootCount A p = A.natDegree := by
  filter_upwards [linear_prime_dyadic P.SplittingField,
    eventually_ge_atTop (separationNorm (integralConjugate hm hP))] with n hn ht
  obtain ⟨p,hp,hlo,hhi,Q,hf,hq⟩ := hn
  let _ : Fact p.Prime := ⟨hp⟩
  let π := (reductionEquiv P.SplittingField hp).symm
    ⟨Q,(mem_linearPrimes _ p Q).mpr ⟨hf,hq⟩⟩
  have h1 := auxiliary_split_of_reduction P hp π
  refine ⟨p,hp,hlo,hhi,h1,?_⟩
  have hd := card_rootSet_eq_natDegree hi.separable (IsAlgClosed.splits (P.map (algebraMap ℚ ℂ)))
  have he : MulAction.fixedBy (P.rootSet ℂ) (1 : P.Gal) = Set.univ := by
    ext x
    simp
  unfold residueRootCount
  rw [rootFrobenius_count hm hP hi (ht.trans_lt hlo) h1, he, Nat.card_univ,
    Nat.card_eq_fintype_card, hd, ← hP, hm.natDegree_map]

/-- No Galois hypothesis on K: use the normal closure only to choose the prime. -/
theorem full_reductions_dyadic (K : Type*) [Field K] [NumberField K] :
    ∀ᶠ n : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ 2*n ∧
      linearMultiplicity K p = Module.finrank ℚ K ∧
      Nat.card (𝓞 K →+* ZMod p) = Module.finrank ℚ K := by
  obtain ⟨θ,hm,_,hd,he⟩ := exists_primitive_polynomial K
  have hi := minpoly.irreducible (IsIntegral.of_finite ℚ (θ : K))
  filter_upwards [split_prime_dyadic hm (integer_minpoly_map θ) hi,
    eventually_ge_atTop θ.exponent] with n hn ht
  obtain ⟨p,hp,hlo,hhi,_,hc⟩ := hn
  have hnd : ¬ p ∣ θ.exponent := fun h => (ht.trans_lt hlo).not_ge (Nat.le_of_dvd he h)
  have ht' := (linearMultiplicity_eq_root_count θ hp hnd).trans (hc.trans hd)
  exact ⟨p,hp,hlo,hhi,ht',(linearMultiplicity_eq_reductions K hp).symm.trans ht'⟩

end FormalDerivativeRiemann.Dedekind
