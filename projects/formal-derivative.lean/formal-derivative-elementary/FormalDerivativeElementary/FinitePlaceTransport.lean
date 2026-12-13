module

public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.NumberTheory.Height.NumberField
import Mathlib.Tactic

public section

/-! Transport all layers of a finite valuation, not just its zero set,
along a field isomorphism. The residue cardinality is unchanged. -/

namespace FormalDerivativeElementary
open NumberField IsDedekindDomain
open scoped Classical WithZero
set_option autoImplicit false

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]

noncomputable def transportPlace (e : K ≃+* L) :
    HeightOneSpectrum (𝓞 K) ≃ HeightOneSpectrum (𝓞 L) :=
  HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e)

omit [NumberField K] [NumberField L] in
theorem transportPlace_ideal (e : K ≃+* L) (P : HeightOneSpectrum (𝓞 K)) :
    (transportPlace e P).asIdeal =
      Ideal.map (RingOfIntegers.mapRingEquiv e).toRingHom P.asIdeal := by
  let f := RingOfIntegers.mapRingEquiv e
  ext y
  change f.symm y ∈ P.asIdeal ↔ y ∈ Ideal.map f.toRingHom P.asIdeal
  rw [Ideal.mem_map_iff_of_surjective f.toRingHom f.surjective]
  exact ⟨fun h => ⟨f.symm y,h,f.apply_symm_apply y⟩,
    fun ⟨x,hx,he⟩ => by change f x = y at he; rwa [← he,f.symm_apply_apply]⟩

theorem transportPlace_norm (e : K ≃+* L) (P : HeightOneSpectrum (𝓞 K)) :
    Ideal.absNorm (transportPlace e P).asIdeal = Ideal.absNorm P.asIdeal := by
  rw [Ideal.absNorm_apply,Ideal.absNorm_apply]
  exact Nat.card_congr (Ideal.quotientEquiv _ _ (RingOfIntegers.mapRingEquiv e)
    (transportPlace_ideal e P)).symm.toEquiv

theorem transportPlace_integral (e : K ≃+* L) (P : HeightOneSpectrum (𝓞 K)) (a : 𝓞 K) :
    (transportPlace e P).intValuation (RingOfIntegers.mapRingEquiv e a) = P.intValuation a := by
  let f := RingOfIntegers.mapRingEquiv e
  let Q := transportPlace e P
  have hm (n : ℕ) : Q.intValuation (f a) ≤ WithZero.exp (-(n:ℤ)) ↔
      P.intValuation a ≤ WithZero.exp (-(n:ℤ)) := by
    rw [Q.intValuation_le_pow_iff_mem,P.intValuation_le_pow_iff_mem,
      show Q.asIdeal = Ideal.map f.toRingHom P.asIdeal from transportPlace_ideal e P,
      ← Ideal.map_pow,Ideal.mem_map_iff_of_surjective f.toRingHom f.surjective]
    exact ⟨fun ⟨x,hx,he⟩ => f.injective he ▸ hx,fun h => ⟨a,h,rfl⟩⟩
  by_cases h : a = 0
  · simp [h]
  have ha := P.intValuation_eq_exp_neg_multiplicity h
  have hb := Q.intValuation_eq_exp_neg_multiplicity (show f a ≠ 0 from (map_ne_zero_iff f f.injective).mpr h)
  change Q.intValuation (f a) = P.intValuation a
  exact le_antisymm (by rw [ha]; exact (hm _).mpr ha.le)
    (by rw [hb]; exact (hm _).mp hb.le)

theorem transportPlace_valuation (e : K ≃+* L) (P : HeightOneSpectrum (𝓞 K)) (x : K) :
    (transportPlace e P).valuation L (e x) = P.valuation K x := by
  have h (a : 𝓞 K) : (transportPlace e P).valuation L (e (algebraMap (𝓞 K) K a)) =
      P.valuation K (algebraMap (𝓞 K) K a) := by
    change (transportPlace e P).valuation L (e (a:K)) = _
    rw [← RingOfIntegers.mapRingEquiv_apply]
    exact ((transportPlace e P).valuation_of_algebraMap _).trans
      ((transportPlace_integral e P a).trans (P.valuation_of_algebraMap a).symm)
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (𝓞 K) x
  rw [map_div₀,map_div₀,map_div₀,h,h]

end FormalDerivativeElementary
