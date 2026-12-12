import FormalDerivativeSzpiro.LocalData
import Mathlib.NumberTheory.NumberField.ClassNumber

/-! A fixed exceptional set for prescribing simultaneous twists. -/
namespace FormalDerivative.Szpiro
open IsDedekindDomain HeightOneSpectrum NumberField
open scoped Classical nonZeroDivisors WithZero

variable {A : Type*} [CommRing A] [IsDedekindDomain A]

private theorem avoids_product {P : HeightOneSpectrum A}
    {T : Finset (HeightOneSpectrum A)} (h : P ∉ T) :
    ¬ P.asIdeal ∣ ∏ Q ∈ T, Q.asIdeal := by
  intro hd
  obtain ⟨Q,hq,hle⟩ := (P.prime.dvd_finsetProd_iff _).mp hd
  have he : Q = P := HeightOneSpectrum.ext
    (Q.isMaximal.eq_of_le P.isPrime.ne_top (Ideal.dvd_iff_le.mp hle))
  exact h (he ▸ hq)

private theorem product_order (T : Finset (HeightOneSpectrum A)) (P : HeightOneSpectrum A)
    {J : Ideal A} (hj : ¬ P.asIdeal ∣ J) :
    multiplicity P.asIdeal (J * ∏ Q ∈ T, Q.asIdeal) = if P ∈ T then 1 else 0 := by
  by_cases hp : P ∈ T
  · rw [ite_eq_left hp, ← T.mul_prod_erase (fun Q => Q.asIdeal) hp, mul_left_comm]
    apply multiplicity_eq_of_dvd_of_not_dvd
    · rw [pow_one]
      exact dvd_mul_right _ _
    · rw [show (1:ℕ)+1 = 2 by rfl, sq, mul_dvd_mul_iff_left P.prime.ne_zero]
      exact fun hd => (P.prime.dvd_or_dvd hd).elim hj
        (avoids_product (Finset.notMem_erase P T))
  · rw [ite_eq_right hp]
    exact multiplicity_eq_zero_of_not_dvd fun hd => (P.prime.dvd_or_dvd hd).elim hj
      (avoids_product hp)

/-- Choose one auxiliary ideal per class *before* the local requests T are known. -/
theorem prescribed_twist_orders (A : Type*) [CommRing A] [IsDedekindDomain A]
    [Finite (ClassGroup A)] :
    ∃ S : Finset (HeightOneSpectrum A), ∀ T : Finset (HeightOneSpectrum A),
      ∃ d : A, d ≠ 0 ∧ ∀ P : HeightOneSpectrum A, P ∉ S →
        P.intValuation d = WithZero.exp (-(if P ∈ T then 1 else 0 : ℤ)) := by
  choose J hJ using (ClassGroup.mk0_surjective (R := A))
  have hfin := Set.finite_iUnion fun c : ClassGroup A =>
    Ideal.finite_factors (nonZeroDivisors.coe_ne_zero (J c))
  refine ⟨hfin.toFinset, ?_⟩
  intro T
  let I : (Ideal A)⁰ := ⟨∏ Q ∈ T, Q.asIdeal, mem_nonZeroDivisors_of_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun Q _ => Q.prime.ne_zero)⟩
  let c := (ClassGroup.mk0 I)⁻¹
  obtain ⟨d,hd,he⟩ := ClassGroup.mk0_eq_mk0_inv_iff.mp
    (show ClassGroup.mk0 (J c) = (ClassGroup.mk0 I)⁻¹ from hJ c)
  refine ⟨d,hd,?_⟩
  intro P hP
  have hj : ¬ P.asIdeal ∣ (J c : Ideal A) := fun h =>
    hP (hfin.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨c,h⟩))
  rw [P.intValuation_eq_exp_neg_multiplicity hd, ← he]
  change WithZero.exp (-(multiplicity P.asIdeal ((J c : Ideal A) *
    ∏ Q ∈ T, Q.asIdeal) : ℤ)) = _
  rw [product_order T P hj]
  split <;> rfl

theorem numberField_twist_orders (K : Type*) [Field K] [NumberField K] :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)), ∀ T : Finset (HeightOneSpectrum (𝓞 K)),
      ∃ d : K, d ≠ 0 ∧ ∀ P : HeightOneSpectrum (𝓞 K), P ∉ S →
        -WithZero.log (P.valuation K d) = if P ∈ T then 1 else 0 := by
  obtain ⟨S,hS⟩ := prescribed_twist_orders (𝓞 K)
  refine ⟨S,fun T => ?_⟩
  obtain ⟨d,hd,h⟩ := hS T
  refine ⟨algebraMap (𝓞 K) K d, (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr hd, ?_⟩
  intro P hp
  rw [P.valuation_of_algebraMap, h P hp, WithZero.log_exp, neg_neg]

end FormalDerivative.Szpiro
