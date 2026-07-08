import FormalDerivativeElementary.PolynomialSieve
import FormalDerivativeElementary.PolynomialFiniteQuotients
import FormalDerivativeElementary.SquarefreePairs

/-!
# `F_q[T]` 平方自由对的自然密度

计数盒为 `Polynomial.degreeLT F d`，即全部次数 `<d` 的多项式，总数 `q^d`。
本文件先建立固定有限素位截断的精确模数、商基数和等大除法纤维。
-/

namespace FormalDerivativeElementary

open Polynomial IsDedekindDomain

noncomputable section

attribute [local instance] Classical.propDecidable

variable (F : Type*) [Field F] [Fintype F]

theorem mem_polynomialDegreeFinset_of_natDegree_eq {P : F[X]} {k : ℕ}
    (hdeg : P.natDegree = k) : P ∈ polynomialDegreeFinset F k := by
  have hlt : P.degree < (k + 1 : ℕ) := by
    by_cases hP : P = 0
    · subst P
      simp
    · exact (Polynomial.natDegree_lt_iff_degree_lt hP).mp (by omega)
  let f : Polynomial.degreeLT F (k + 1) :=
    ⟨P, Polynomial.mem_degreeLT.mpr hlt⟩
  exact Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr
    ⟨Finset.mem_univ f, hdeg⟩, rfl⟩

/-- 截断素位：次数 `≤z` 的首一不可约多项式。 -/
def polynomialFinitePlaces (z : ℕ) : Finset F[X] :=
  (Finset.range (z + 1)).biUnion (fun k =>
    (polynomialDegreeFinset F k).filter (fun P => P.Monic ∧ Irreducible P))

theorem mem_polynomialFinitePlaces_iff {z : ℕ} {P : F[X]} :
    P ∈ polynomialFinitePlaces F z ↔ P.Monic ∧ Irreducible P ∧ P.natDegree ≤ z := by
  rw [polynomialFinitePlaces, Finset.mem_biUnion]
  constructor
  · rintro ⟨k, hk, hP⟩
    have hPk := Finset.mem_filter.mp hP
    exact ⟨hPk.2.1, hPk.2.2,
      (natDegree_eq_of_mem_polynomialDegreeFinset F hPk.1).trans_le
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))⟩
  · rintro ⟨hmonic, hirr, hdeg⟩
    refine ⟨P.natDegree, Finset.mem_range.mpr (Nat.lt_succ_of_le hdeg),
      Finset.mem_filter.mpr ⟨mem_polynomialDegreeFinset_of_natDegree_eq F rfl,
        hmonic, hirr⟩⟩

theorem monic_of_mem_polynomialFinitePlaces {z : ℕ} {P : F[X]}
    (hP : P ∈ polynomialFinitePlaces F z) : P.Monic :=
  (mem_polynomialFinitePlaces_iff F).mp hP |>.1

theorem irreducible_of_mem_polynomialFinitePlaces {z : ℕ} {P : F[X]}
    (hP : P ∈ polynomialFinitePlaces F z) : Irreducible P :=
  (mem_polynomialFinitePlaces_iff F).mp hP |>.2.1

/-- 首一不可约多项式给出 `F[X]` 的高度一素位。 -/
noncomputable def polynomialPlace (P : F[X]) (hP : Irreducible P) :
    HeightOneSpectrum F[X] := by
  have hprime : Prime (Ideal.span {P}) := by
    apply Ideal.prime_of_isPrime
    · intro hbot
      exact hP.ne_zero (Ideal.span_singleton_eq_bot.mp hbot)
    · exact (Ideal.span_singleton_prime hP.ne_zero).mpr
        (UniqueFactorizationMonoid.irreducible_iff_prime.mp hP)
  exact HeightOneSpectrum.ofPrime hprime

@[simp]
theorem polynomialPlace_asIdeal {P : F[X]} (hP : Irreducible P) :
    (polynomialPlace F P hP).asIdeal = Ideal.span {P} := rfl

/-- 截断模数 `M_z=∏P²`。 -/
def polynomialPairModulus (z : ℕ) : F[X] :=
  ∏ P ∈ polynomialFinitePlaces F z, P ^ 2

theorem monic_polynomialPairModulus (z : ℕ) : (polynomialPairModulus F z).Monic := by
  apply Polynomial.monic_prod_of_monic
  intro P hP
  exact (monic_of_mem_polynomialFinitePlaces F hP).pow 2

theorem ne_zero_polynomialPairModulus (z : ℕ) : polynomialPairModulus F z ≠ 0 :=
  (monic_polynomialPairModulus F z).ne_zero

theorem natDegree_polynomialPairModulus (z : ℕ) :
    (polynomialPairModulus F z).natDegree =
      ∑ P ∈ polynomialFinitePlaces F z, 2 * P.natDegree := by
  rw [polynomialPairModulus, Polynomial.natDegree_prod _ _ (fun P hP =>
    pow_ne_zero 2 (irreducible_of_mem_polynomialFinitePlaces F hP).ne_zero)]
  apply Finset.sum_congr rfl
  intro P _hP
  rw [Polynomial.natDegree_pow]

/-- `1∉(P²)`，因为非常数不可约多项式不是单位。 -/
theorem one_not_mem_span_singleton_sq_of_irreducible {P : F[X]}
    (hP : Irreducible P) : (1 : F[X]) ∉ Ideal.span {P} ^ 2 := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  intro hdvd
  have hunit : IsUnit (P ^ 2) := isUnit_iff_dvd_one.mpr hdvd
  have hPunit : IsUnit P := by
    rw [isUnit_pow_iff (by norm_num)] at hunit
    exact hunit
  exact hP.not_isUnit hPunit

theorem card_polynomialQuotient_span (z : ℕ) {P : F[X]}
    (hP : P ∈ polynomialFinitePlaces F z) :
    Nat.card (F[X] ⧸ Ideal.span {P}) = (Fintype.card F : ℕ) ^ P.natDegree := by
  have hmonic := monic_of_mem_polynomialFinitePlaces F hP
  haveI : Module.Finite F (F[X] ⧸ Ideal.span {P}) := hmonic.finite_quotient
  rw [Module.natCard_eq_pow_finrank (K := F), finrank_quotient_span_eq_natDegree]
  simp

/-- CRT 乘积中每个局部因子的显式值。 -/
theorem polynomialPairLocalCard_eq (z : ℕ) {P : F[X]}
    (hP : P ∈ polynomialFinitePlaces F z) :
    Nat.card (F[X] ⧸ (polynomialPlace F P
      (irreducible_of_mem_polynomialFinitePlaces F hP)).asIdeal) ^ 2 -
        (if (1 : F[X]) ∈ (polynomialPlace F P
          (irreducible_of_mem_polynomialFinitePlaces F hP)).asIdeal ^ 2 then 1 else 2) =
      (Fintype.card F : ℕ) ^ (2 * P.natDegree) - 2 := by
  let hirr := irreducible_of_mem_polynomialFinitePlaces F hP
  rw [polynomialPlace_asIdeal, card_polynomialQuotient_span F z hP,
    ite_eq_right (one_not_mem_span_singleton_sq_of_irreducible F hirr),
    ← pow_mul, Nat.mul_comm P.natDegree 2]

/-- 每个截断素位的局部好类数为 `q^(2degP)-2`。 -/
theorem card_polynomialPairLocal (z : ℕ) {P : F[X]}
    (hP : P ∈ polynomialFinitePlaces F z) :
    Nat.card (SquarefreePairLocal (polynomialPlace F P
      (irreducible_of_mem_polynomialFinitePlaces F hP)).asIdeal 1) =
      (Fintype.card F : ℕ) ^ (2 * P.natDegree) - 2 := by
  letI : Ring.HasFiniteQuotients F[X] := polynomial_hasFiniteQuotients F
  rw [card_squarefreePairLocal_eq]
  exact polynomialPairLocalCard_eq F z hP

/-- 截断素位的依赖子类型。 -/
abbrev PolynomialFinitePlace (z : ℕ) := {P : F[X] // P ∈ polynomialFinitePlaces F z}

/-- 子类型索引到高度一素位的映射。 -/
noncomputable def polynomialFinitePlace (z : ℕ) (P : PolynomialFinitePlace F z) :
    HeightOneSpectrum F[X] :=
  polynomialPlace F P.1 (irreducible_of_mem_polynomialFinitePlaces F P.2)

theorem polynomialFinitePlace_injective (z : ℕ) :
    Function.Injective (polynomialFinitePlace F z) := by
  intro P Q hideal
  apply Subtype.ext
  have hspan : Ideal.span {P.1} = Ideal.span {Q.1} := by
    simpa only [polynomialFinitePlace, polynomialPlace_asIdeal] using
      congrArg HeightOneSpectrum.asIdeal hideal
  have hassoc : Associated P.1 Q.1 := Ideal.span_singleton_eq_span_singleton.mp hspan
  exact eq_of_monic_of_associated
    (monic_of_mem_polynomialFinitePlaces F P.2)
    (monic_of_mem_polynomialFinitePlaces F Q.2) hassoc

/-- CRT 给出的截断全局好类数。 -/
noncomputable def polynomialPairGoodClasses (z : ℕ) : Type _ :=
  SquarefreePairWindow (Finset.univ : Finset (PolynomialFinitePlace F z))
    (polynomialFinitePlace F z) 1

theorem card_polynomialPairGoodClasses (z : ℕ) :
    Nat.card (polynomialPairGoodClasses F z) =
      ∏ P : PolynomialFinitePlace F z,
        ((Fintype.card F : ℕ) ^ (2 * P.1.natDegree) - 2) := by
  letI : Ring.HasFiniteQuotients F[X] := polynomial_hasFiniteQuotients F
  rw [polynomialPairGoodClasses, card_squarefreePairWindow _ _ _ (by
    intro P _hP Q _hQ hPQ
    exact (polynomialFinitePlace_injective F z).ne hPQ)]
  apply Finset.prod_congr rfl
  intro P _hP
  exact polynomialPairLocalCard_eq F z P.2

theorem card_polynomialPairGoodClasses_eq_prod (z : ℕ) :
    Nat.card (polynomialPairGoodClasses F z) =
      ∏ P ∈ polynomialFinitePlaces F z,
        ((Fintype.card F : ℕ) ^ (2 * P.natDegree) - 2) := by
  rw [card_polynomialPairGoodClasses]
  exact (Finset.prod_subtype (polynomialFinitePlaces F z) (fun _ => Iff.rfl)
    (fun P => (Fintype.card F : ℕ) ^ (2 * P.natDegree) - 2)).symm

/-- 模数理想与各素位平方理想的 CRT 乘积一致。 -/
theorem prod_polynomialPlace_sq_eq_span_pairModulus (z : ℕ) :
    ∏ P : PolynomialFinitePlace F z, (polynomialFinitePlace F z P).asIdeal ^ 2 =
      Ideal.span {polynomialPairModulus F z} := by
  have hprod : ∏ P ∈ polynomialFinitePlaces F z, (Ideal.span {P}) ^ 2 =
      Ideal.span {polynomialPairModulus F z} := by
    simp_rw [Ideal.span_singleton_pow]
    rw [polynomialPairModulus]
    have hspan : ∀ s : Finset F[X],
        ∏ P ∈ s, Ideal.span {P ^ 2} = Ideal.span {∏ P ∈ s, P ^ 2} := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, ih,
          Ideal.span_singleton_mul_span_singleton]
    exact hspan (polynomialFinitePlaces F z)
  change ∏ P : PolynomialFinitePlace F z, (Ideal.span {P.1}) ^ 2 = _
  rw [← Finset.prod_subtype (polynomialFinitePlaces F z) (fun _ => Iff.rfl)
    (fun P => (Ideal.span {P}) ^ 2)]
  exact hprod

/-- 任意非零多项式 `g` 的商 `F[X]/(g)` 的基数为 `q^{deg g}`。 -/
theorem card_polynomialQuotient_span_of_ne_zero (g : F[X]) (hg : g ≠ 0) :
    Nat.card (F[X] ⧸ Ideal.span {g}) = (Fintype.card F : ℕ) ^ g.natDegree := by
  -- Scale `g` to a monic generator without changing the ideal.
  let c : F := g.leadingCoeff
  let g' : F[X] := C c⁻¹ * g
  have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg
  have hg' : g'.Monic := by
    change (C c⁻¹ * g).Monic
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hc]
  have hCunit : IsUnit (C c⁻¹ : F[X]) :=
    Polynomial.isUnit_C.mpr (Units.mk0 c⁻¹ (inv_ne_zero hc)).isUnit
  have hassoc : Associated g' g := by
    dsimp [g']
    exact associated_unit_mul_left g (C c⁻¹) hCunit
  have hspan : Ideal.span {g'} = Ideal.span {g} :=
    Ideal.span_singleton_eq_span_singleton.mpr hassoc
  haveI : Module.Finite F (F[X] ⧸ Ideal.span {g'}) := hg'.finite_quotient
  rw [← hspan, Module.natCard_eq_pow_finrank (K := F),
    finrank_quotient_span_eq_natDegree]
  have hdeg : g'.natDegree = g.natDegree := by
    dsimp [g']
    rw [Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr (inv_ne_zero hc)) hg,
      Polynomial.natDegree_C, zero_add]
  rw [hdeg, Nat.card_eq_fintype_card]

theorem card_polynomialPairModulusQuotient (z : ℕ) :
    Nat.card (F[X] ⧸ Ideal.span {polynomialPairModulus F z}) =
      (Fintype.card F : ℕ) ^ (polynomialPairModulus F z).natDegree :=
  card_polynomialQuotient_span_of_ne_zero F _ (ne_zero_polynomialPairModulus F z)

end

end FormalDerivativeElementary
