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

section DivisionFibers

variable {M : F[X]} (hM : M.Monic) {D e : ℕ} (hD : M.natDegree = D)

include hM hD

theorem degree_lt_of_mem_degreeLT_D (r : Polynomial.degreeLT F D) :
    (r : F[X]).degree < M.degree := by
  by_cases hr0 : (r : F[X]) = 0
  · rw [hr0, Polynomial.degree_zero]
    rw [Polynomial.degree_eq_natDegree hM.ne_zero]
    exact WithBot.bot_lt_coe M.natDegree
  · have hrdeg : (r : F[X]).natDegree < D :=
      (Polynomial.natDegree_lt_iff_degree_lt hr0).mpr (Polynomial.mem_degreeLT.mp r.2)
    rw [Polynomial.degree_eq_natDegree hr0,
      Polynomial.degree_eq_natDegree hM.ne_zero, hD]
    exact WithBot.coe_lt_coe.mpr hrdeg

/-- 首一多项式除法把次数 `<D+e` 的多项式分解为余数与次数 `<e` 的商。 -/
def polynomialDivModEquiv (d : ℕ) (hd : d = D + e) :
    Polynomial.degreeLT F d ≃ Polynomial.degreeLT F D × Polynomial.degreeLT F e where
  toFun f :=
    (⟨(f : F[X]) %ₘ M, by
      rw [Polynomial.mem_degreeLT]
      have hrem := Polynomial.degree_modByMonic_lt (f : F[X]) hM
      rw [Polynomial.degree_eq_natDegree hM.ne_zero, hD] at hrem
      exact hrem.trans_le (le_refl (D : WithBot ℕ))⟩,
     ⟨(f : F[X]) /ₘ M, by
      rw [Polynomial.mem_degreeLT]
      by_cases hq : (f : F[X]) /ₘ M = 0
      · rw [hq, Polynomial.degree_zero]
        exact WithBot.bot_lt_coe e
      · have hqdeg : ((f : F[X]) /ₘ M).natDegree =
            (f : F[X]).natDegree - D := by
          rw [Polynomial.natDegree_divByMonic (f : F[X]) hM, hD]
        have hf0 : (f : F[X]) ≠ 0 := by
          intro hf0
          exact hq (by rw [hf0, Polynomial.zero_divByMonic])
        have hfdeg : (f : F[X]).natDegree < d :=
          (Polynomial.natDegree_lt_iff_degree_lt hf0).mpr
            (Polynomial.mem_degreeLT.mp f.2)
        have hfD : D ≤ (f : F[X]).natDegree := by
          by_contra hltD
          have hdegf : (f : F[X]).degree < M.degree := by
            rw [Polynomial.degree_eq_natDegree hf0,
              Polynomial.degree_eq_natDegree hM.ne_zero, hD]
            exact WithBot.coe_lt_coe.mpr (lt_of_not_ge hltD)
          exact hq ((Polynomial.divByMonic_eq_zero_iff hM).mpr hdegf)
        have hqlt : ((f : F[X]) /ₘ M).natDegree < e := by
          rw [hqdeg]
          omega
        exact (Polynomial.natDegree_lt_iff_degree_lt hq).mp hqlt⟩)
  invFun rq :=
    ⟨(rq.1 : F[X]) + M * (rq.2 : F[X]), by
      rw [Polynomial.mem_degreeLT]
      have hr : (rq.1 : F[X]).degree < M.degree :=
        degree_lt_of_mem_degreeLT_D (F := F) (hM := hM) (hD := hD) rq.1
      have hq : (M * (rq.2 : F[X])).degree < (D + e : ℕ) := by
        by_cases hq0 : (rq.2 : F[X]) = 0
        · rw [hq0, mul_zero, Polynomial.degree_zero]
          exact WithBot.bot_lt_coe _
        · have hqdeg : (rq.2 : F[X]).natDegree < e :=
            (Polynomial.natDegree_lt_iff_degree_lt hq0).mpr
              (Polynomial.mem_degreeLT.mp rq.2.2)
          have hprod0 : M * (rq.2 : F[X]) ≠ 0 := mul_ne_zero hM.ne_zero hq0
          rw [Polynomial.degree_eq_natDegree hprod0, Polynomial.natDegree_mul hM.ne_zero hq0, hD]
          exact WithBot.coe_lt_coe.mpr (Nat.add_lt_add_left hqdeg D)
      by_cases he0 : e = 0
      · subst e
        have hqzero : (rq.2 : F[X]) = 0 := by
          by_contra hqne
          have hqdeg : (rq.2 : F[X]).natDegree < 0 :=
            (Polynomial.natDegree_lt_iff_degree_lt hqne).mpr
              (Polynomial.mem_degreeLT.mp rq.2.2)
          omega
        rw [hqzero, mul_zero, add_zero]
        exact hr.trans_le (by
          rw [Polynomial.degree_eq_natDegree hM.ne_zero, hD, hd]
          exact le_refl (D : WithBot ℕ))
      · have hepos : 0 < e := Nat.pos_of_ne_zero he0
        by_cases hq0 : (rq.2 : F[X]) = 0
        · rw [hq0, mul_zero, add_zero]
          exact hr.trans (by
            rw [Polynomial.degree_eq_natDegree hM.ne_zero, hD, hd]
            exact WithBot.coe_lt_coe.mpr (Nat.lt_add_of_pos_right hepos))
        · have hq0ne : (rq.2 : F[X]) ≠ 0 := hq0
          have hproddeg : M.degree ≤ (M * (rq.2 : F[X])).degree := by
            rw [Polynomial.degree_eq_natDegree hM.ne_zero,
              Polynomial.degree_eq_natDegree (mul_ne_zero hM.ne_zero hq0ne),
              Polynomial.natDegree_mul hM.ne_zero hq0ne]
            exact WithBot.coe_le_coe.mpr (Nat.le_add_right _ _)
          have hadd : (rq.1 : F[X]).degree < (M * (rq.2 : F[X])).degree :=
            lt_of_lt_of_le hr hproddeg
          rw [Polynomial.degree_add_eq_right_of_degree_lt hadd]
          exact hq.trans_le (by rw [hd])⟩
  left_inv f := by
    apply Subtype.ext
    exact (Polynomial.modByMonic_add_div (f : F[X]) M)
  right_inv rq := by
    apply Prod.ext
    · apply Subtype.ext
      have hdecomp : ((rq.1 : F[X]) + M * (rq.2 : F[X])) %ₘ M = (rq.1 : F[X]) :=
        (Polynomial.div_modByMonic_unique (rq.2 : F[X]) (rq.1 : F[X]) hM
          ⟨rfl, degree_lt_of_mem_degreeLT_D (F := F) (hM := hM) (hD := hD) rq.1⟩).2
      exact hdecomp
    · apply Subtype.ext
      exact (Polynomial.div_modByMonic_unique (rq.2 : F[X]) (rq.1 : F[X]) hM
        ⟨rfl, degree_lt_of_mem_degreeLT_D (F := F) (hM := hM) (hD := hD) rq.1⟩).1

end DivisionFibers

section ResidueRepresentatives

variable {M : F[X]} (hM : M.Monic) {D : ℕ} (hD : M.natDegree = D)

include hM hD

/-- 次数 `<D` 的余数到商环 `F[X]/(M)` 的自然映射。 -/
noncomputable def polynomialResidueToQuotient :
    Polynomial.degreeLT F D → F[X] ⧸ Ideal.span {M} :=
  fun r => Ideal.Quotient.mk _ (r : F[X])

theorem polynomialResidueToQuotient_injective :
    Function.Injective (polynomialResidueToQuotient (F := F) (M := M) (D := D)) := by
  intro r s hrs
  apply Subtype.ext
  have heq : (r : F[X]) - (s : F[X]) ∈ Ideal.span {M} :=
    Ideal.Quotient.eq.mp hrs
  have hdvd : M ∣ (r : F[X]) - (s : F[X]) := by
    rwa [Ideal.mem_span_singleton] at heq
  have hmod : (r : F[X]) %ₘ M = (s : F[X]) %ₘ M :=
    Polynomial.modByMonic_eq_of_dvd_sub hM hdvd
  rwa [Polynomial.modByMonic_eq_self_iff hM |>.mpr
      (degree_lt_of_mem_degreeLT_D (F := F) (hM := hM) (hD := hD) r),
    Polynomial.modByMonic_eq_self_iff hM |>.mpr
      (degree_lt_of_mem_degreeLT_D (F := F) (hM := hM) (hD := hD) s)] at hmod

theorem polynomialResidueToQuotient_surjective :
    Function.Surjective (polynomialResidueToQuotient (F := F) (M := M) (D := D)) := by
  intro a
  refine Quotient.inductionOn a ?_
  intro f
  let r : Polynomial.degreeLT F D := ⟨f %ₘ M, by
    rw [Polynomial.mem_degreeLT]
    have hrem := Polynomial.degree_modByMonic_lt f hM
    rw [Polynomial.degree_eq_natDegree hM.ne_zero, hD] at hrem
    exact hrem⟩
  refine ⟨r, ?_⟩
  apply Ideal.Quotient.eq.mpr
  have hdecomp : (r : F[X]) - f = M * (-(f /ₘ M)) := by
    have h := Polynomial.modByMonic_add_div f M
    dsimp only [r]
    linear_combination h
  rw [hdecomp]
  exact Ideal.mem_span_singleton.mpr ⟨-(f /ₘ M), rfl⟩

noncomputable def polynomialResidueQuotientEquiv :
    Polynomial.degreeLT F D ≃ F[X] ⧸ Ideal.span {M} :=
  Equiv.ofBijective _ ⟨polynomialResidueToQuotient_injective
    (F := F) (M := M) (hM := hM) (D := D) (hD := hD),
    polynomialResidueToQuotient_surjective
      (F := F) (M := M) (hM := hM) (D := D) (hD := hD)⟩

@[simp]
theorem polynomialResidueQuotientEquiv_apply (r : Polynomial.degreeLT F D) :
    polynomialResidueQuotientEquiv (F := F) (M := M) (hM := hM) (D := D) (hD := hD) r =
      Ideal.Quotient.mk _ (r : F[X]) := rfl

end ResidueRepresentatives

section ExactWindowCount

/-- 截断模数的次数，即 `∑ 2 deg P`。 -/
def polynomialPairDegree (z : ℕ) : ℕ :=
  (polynomialPairModulus F z).natDegree

/-- 有限窗口条件：`S_z` 中每个 `P²` 都不同时整除 `f` 与 `f+1`。 -/
def polynomialPairAvoids (z : ℕ) (f : F[X]) : Prop :=
  ∀ P ∈ polynomialFinitePlaces F z, ¬ P ^ 2 ∣ f ∧ ¬ P ^ 2 ∣ f + 1

instance (z : ℕ) (f : F[X]) : Decidable (polynomialPairAvoids F z f) := by
  unfold polynomialPairAvoids
  infer_instance

/-- 次数盒中满足有限窗口条件的点数。 -/
def polynomialPairWindowCount (z d : ℕ) : ℕ :=
  (Finset.univ.filter (fun f : Polynomial.degreeLT F d =>
    polynomialPairAvoids F z (f : F[X]))).card

theorem polynomial_sq_dvd_iff_mk_eq_zero (P f : F[X]) :
    P ^ 2 ∣ f ↔ Ideal.Quotient.mk (Ideal.span {P} ^ 2) f = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]

theorem polynomial_sq_dvd_iff_place_mk_eq_zero {z : ℕ}
    (P : PolynomialFinitePlace F z) (f : F[X]) :
    P.1 ^ 2 ∣ f ↔
      Ideal.Quotient.mk ((polynomialFinitePlace F z P).asIdeal ^ 2) f = 0 := by
  simp only [polynomialFinitePlace, polynomialPlace_asIdeal]
  exact polynomial_sq_dvd_iff_mk_eq_zero F P.1 f

/-- 从模 `M_z` 的商投影到每个 `P²` 的商。 -/
noncomputable def polynomialPairProjection (z : ℕ) (P : PolynomialFinitePlace F z) :
    (F[X] ⧸ Ideal.span {polynomialPairModulus F z}) →+*
      F[X] ⧸ (polynomialFinitePlace F z P).asIdeal ^ 2 :=
  Ideal.Quotient.factor (by
    apply Ideal.dvd_iff_le.mp
    rw [← prod_polynomialPlace_sq_eq_span_pairModulus F z]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ P))

theorem polynomialPairProjection_mk (z : ℕ) (P : PolynomialFinitePlace F z) (f : F[X]) :
    polynomialPairProjection F z P (Ideal.Quotient.mk _ f) =
      Ideal.Quotient.mk _ f := by
  exact Ideal.Quotient.factor_mk _ f

/-- 模 `M_z` 商上的全局好类谓词。 -/
def polynomialPairQuotientGood (z : ℕ)
    (a : F[X] ⧸ Ideal.span {polynomialPairModulus F z}) : Prop :=
  ∀ P : PolynomialFinitePlace F z,
    polynomialPairProjection F z P a ≠ 0 ∧
      polynomialPairProjection F z P a + Ideal.Quotient.mk _ 1 ≠ 0

/-- 次数 `<D_z` 的好余数代表。 -/
def polynomialPairGoodResidues (z : ℕ) : Type _ :=
  {r : Polynomial.degreeLT F (polynomialPairDegree F z) // polynomialPairAvoids F z r}

/-- 商中的全局好谓词与 CRT 窗口谓词一致。 -/
theorem polynomialPairQuotientGood_iff_window (z : ℕ)
    (a : F[X] ⧸ Ideal.span {polynomialPairModulus F z}) :
    polynomialPairQuotientGood F z a ↔
      ∀ P (hP : P ∈ (Finset.univ : Finset (PolynomialFinitePlace F z))),
        squarefreePairWindowFactor (Finset.univ : Finset (PolynomialFinitePlace F z))
          (polynomialFinitePlace F z) P hP
          ((Ideal.quotientEquivAlgOfEq F (prod_polynomialPlace_sq_eq_span_pairModulus F z).symm) a) ≠ 0 ∧
        squarefreePairWindowFactor (Finset.univ : Finset (PolynomialFinitePlace F z))
          (polynomialFinitePlace F z) P hP
          ((Ideal.quotientEquivAlgOfEq F (prod_polynomialPlace_sq_eq_span_pairModulus F z).symm) a) +
            Ideal.Quotient.mk _ 1 ≠ 0 := by
  induction a using Quotient.inductionOn with
  | h f =>
    change polynomialPairQuotientGood F z (Ideal.Quotient.mk _ f) ↔ _
    simp only [polynomialPairQuotientGood, Ideal.Quotient.mk_eq_mk]
    have hproj : ∀ P : PolynomialFinitePlace F z,
        polynomialPairProjection F z P (Ideal.Quotient.mk _ f) =
          Ideal.Quotient.mk _ f := fun P => polynomialPairProjection_mk F z P f
    have hcrt : ∀ (P : PolynomialFinitePlace F z)
        (hP : P ∈ (Finset.univ : Finset (PolynomialFinitePlace F z))),
        squarefreePairWindowFactor (Finset.univ : Finset (PolynomialFinitePlace F z))
          (polynomialFinitePlace F z) P hP
          ((Ideal.quotientEquivAlgOfEq F
            (prod_polynomialPlace_sq_eq_span_pairModulus F z).symm)
            (Ideal.Quotient.mk _ f)) = Ideal.Quotient.mk _ f := by
      intro P hP
      change Ideal.Quotient.factor _ (Ideal.quotientEquivAlgOfEq F _
        (Ideal.Quotient.mk _ f)) = Ideal.Quotient.mk _ f
      rw [Ideal.quotientEquivAlgOfEq_mk, Ideal.Quotient.factor_mk]
    constructor
    · intro h P hP
      have hp := h P
      change polynomialPairProjection F z P (Ideal.Quotient.mk _ f) ≠ 0 ∧
        polynomialPairProjection F z P (Ideal.Quotient.mk _ f) +
          Ideal.Quotient.mk _ 1 ≠ 0 at hp
      rw [hproj P] at hp
      change squarefreePairWindowFactor _ _ P hP
          ((Ideal.quotientEquivAlgOfEq F _) (Ideal.Quotient.mk _ f)) ≠ 0 ∧
        squarefreePairWindowFactor _ _ P hP
          ((Ideal.quotientEquivAlgOfEq F _) (Ideal.Quotient.mk _ f)) +
            Ideal.Quotient.mk _ 1 ≠ 0
      rw [hcrt P hP]
      exact hp
    · intro h P
      have hp := h P (Finset.mem_univ P)
      change squarefreePairWindowFactor _ _ P (Finset.mem_univ P)
          ((Ideal.quotientEquivAlgOfEq F _) (Ideal.Quotient.mk _ f)) ≠ 0 ∧
        squarefreePairWindowFactor _ _ P (Finset.mem_univ P)
          ((Ideal.quotientEquivAlgOfEq F _) (Ideal.Quotient.mk _ f)) +
            Ideal.Quotient.mk _ 1 ≠ 0 at hp
      rw [hcrt P (Finset.mem_univ P)] at hp
      change polynomialPairProjection F z P (Ideal.Quotient.mk _ f) ≠ 0 ∧
        polynomialPairProjection F z P (Ideal.Quotient.mk _ f) +
          Ideal.Quotient.mk _ 1 ≠ 0
      rw [hproj P]
      exact hp

/-- 全局好商类与已有 CRT 好类类型等价。 -/
noncomputable def polynomialPairQuotientGoodEquivGoodClasses (z : ℕ) :
    {a : F[X] ⧸ Ideal.span {polynomialPairModulus F z} //
      polynomialPairQuotientGood F z a} ≃ polynomialPairGoodClasses F z := by
  let e := (Ideal.quotientEquivAlgOfEq F
    (prod_polynomialPlace_sq_eq_span_pairModulus F z).symm).toEquiv
  change {a // polynomialPairQuotientGood F z a} ≃
    {a : F[X] ⧸ ∏ P : PolynomialFinitePlace F z,
      (polynomialFinitePlace F z P).asIdeal ^ 2 // _}
  exact Equiv.subtypeEquiv e (polynomialPairQuotientGood_iff_window F z)

/-- 余数代表的局部非零条件恰好是 `P²` 不整除。 -/
theorem polynomialPairQuotientGood_mk_iff_avoids (z : ℕ) (f : F[X]) :
    polynomialPairQuotientGood F z (Ideal.Quotient.mk _ f) ↔
      polynomialPairAvoids F z f := by
  have hlocal : ∀ P : PolynomialFinitePlace F z,
      (polynomialPairProjection F z P (Ideal.Quotient.mk _ f) ≠ 0 ∧
        polynomialPairProjection F z P (Ideal.Quotient.mk _ f) +
          Ideal.Quotient.mk _ 1 ≠ 0) ↔
        ¬ P.1 ^ 2 ∣ f ∧ ¬ P.1 ^ 2 ∣ f + 1 := by
    intro P
    rw [polynomialPairProjection_mk]
    rw [← map_add (Ideal.Quotient.mk ((polynomialFinitePlace F z P).asIdeal ^ 2)) f 1,
      polynomial_sq_dvd_iff_place_mk_eq_zero F P f,
      polynomial_sq_dvd_iff_place_mk_eq_zero F P (f + 1)]
  simp only [polynomialPairQuotientGood, hlocal, polynomialPairAvoids,
    Subtype.forall]

/-- 好余数代表与 CRT 好类等价。 -/
noncomputable def polynomialPairGoodResiduesEquivGoodClasses (z : ℕ) :
    polynomialPairGoodResidues F z ≃ polynomialPairGoodClasses F z := by
  let M := polynomialPairModulus F z
  have hM : M.Monic := monic_polynomialPairModulus F z
  have hD : M.natDegree = polynomialPairDegree F z := rfl
  let e := polynomialResidueQuotientEquiv (F := F) (M := M)
    (hM := hM) (D := polynomialPairDegree F z) (hD := hD)
  apply (Equiv.trans (Equiv.subtypeEquiv e ?_)
    (polynomialPairQuotientGoodEquivGoodClasses F z))
  intro r
  exact (polynomialPairQuotientGood_mk_iff_avoids F z (r : F[X])).symm

theorem card_polynomialPairGoodResidues (z : ℕ) :
    Nat.card (polynomialPairGoodResidues F z) =
      ∏ P ∈ polynomialFinitePlaces F z,
        ((Fintype.card F : ℕ) ^ (2 * P.natDegree) - 2) := by
  rw [Nat.card_congr (polynomialPairGoodResiduesEquivGoodClasses F z)]
  exact card_polynomialPairGoodClasses_eq_prod F z

/-- 次数盒中满足有限窗口条件的点组成的子类型。 -/
abbrev polynomialPairWindowPoints (z d : ℕ) :=
  {f : Polynomial.degreeLT F d // polynomialPairAvoids F z (f : F[X])}

/-- 给 `f` 加上一个被 `M_z` 整除的多项式，不改变有限窗口条件。 -/
theorem polynomialPairAvoids_eq_of_eq_add_mul_modulus (z : ℕ)
    {f r q : F[X]} (hdec : f = r + polynomialPairModulus F z * q) :
    polynomialPairAvoids F z f ↔ polynomialPairAvoids F z r := by
  have hdiv : ∀ P ∈ polynomialFinitePlaces F z,
      P ^ 2 ∣ polynomialPairModulus F z * q := by
    intro P hP
    exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun Q => Q ^ 2) hP) q
  have hshift : ∀ P ∈ polynomialFinitePlaces F z, ∀ s : F[X],
      (P ^ 2 ∣ s + polynomialPairModulus F z * q) ↔ P ^ 2 ∣ s := by
    intro P hP s
    exact dvd_add_left (hdiv P hP)
  constructor
  · intro hf P hP
    have h := hf P hP
    rw [hdec] at h
    have hfirst : ¬ P ^ 2 ∣ r := by
      intro hr
      exact h.1 ((hshift P hP r).mpr hr)
    have hsecond : ¬ P ^ 2 ∣ r + 1 := by
      intro hr
      apply h.2
      rw [show r + polynomialPairModulus F z * q + 1 =
        (r + 1) + polynomialPairModulus F z * q by ring, hshift P hP (r + 1)]
      exact hr
    exact ⟨hfirst, hsecond⟩
  · intro hr P hP
    have h := hr P hP
    rw [hdec]
    have hfirst : ¬ P ^ 2 ∣ r + polynomialPairModulus F z * q := by
      intro hdvd
      exact h.1 ((hshift P hP r).mp hdvd)
    have hsecond : ¬ P ^ 2 ∣ r + polynomialPairModulus F z * q + 1 := by
      rw [show r + polynomialPairModulus F z * q + 1 =
        (r + 1) + polynomialPairModulus F z * q by ring, hshift P hP (r + 1)]
      exact h.2
    exact ⟨hfirst, hsecond⟩

/-- 次数盒好点与“好余数 × 商次数盒”等价。 -/
noncomputable def polynomialPairWindowPointsEquiv (z d e : ℕ)
    (hd : d = polynomialPairDegree F z + e) :
    polynomialPairWindowPoints F z d ≃
      polynomialPairGoodResidues F z × Polynomial.degreeLT F e := by
  let M := polynomialPairModulus F z
  have hM : M.Monic := monic_polynomialPairModulus F z
  have hD : M.natDegree = polynomialPairDegree F z := rfl
  let ed := polynomialDivModEquiv (F := F) (M := M) (hM := hM)
    (D := polynomialPairDegree F z) (e := e) (hD := hD) d hd
  have hprop : ∀ f : Polynomial.degreeLT F d,
      polynomialPairAvoids F z (f : F[X]) ↔
        polynomialPairAvoids F z ((ed f).1 : F[X]) := by
    intro f
    have hdec : (f : F[X]) = ((ed f).1 : F[X]) + M * ((ed f).2 : F[X]) :=
      (Polynomial.modByMonic_add_div (f : F[X]) M).symm
    exact polynomialPairAvoids_eq_of_eq_add_mul_modulus F z hdec
  let e' : {rq : Polynomial.degreeLT F (polynomialPairDegree F z) × Polynomial.degreeLT F e //
        polynomialPairAvoids F z (rq.1 : F[X])} ≃
      polynomialPairGoodResidues F z × Polynomial.degreeLT F e := {
    toFun := fun rq => (⟨rq.1.1, rq.2⟩, rq.1.2)
    invFun := fun rq => ⟨(rq.1.1, rq.2), rq.1.2⟩
    left_inv := by intro rq; apply Subtype.ext; rfl
    right_inv := by intro rq; apply Prod.ext <;> rfl }
  exact (Equiv.subtypeEquiv ed hprop).trans e'

theorem card_polynomialPairWindowPoints (z d e : ℕ)
    (hd : d = polynomialPairDegree F z + e) :
    Nat.card (polynomialPairWindowPoints F z d) =
      (∏ P ∈ polynomialFinitePlaces F z,
        ((Fintype.card F : ℕ) ^ (2 * P.natDegree) - 2)) *
          Fintype.card F ^ e := by
  rw [Nat.card_congr (polynomialPairWindowPointsEquiv F z d e hd), Nat.card_prod,
    card_polynomialPairGoodResidues, Nat.card_eq_fintype_card,
    card_polynomialDegreeLT]

theorem polynomialPairWindowCount_eq_card_points (z d : ℕ) :
    polynomialPairWindowCount F z d =
      Nat.card (polynomialPairWindowPoints F z d) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

/-- **固定截断的精确次数盒计数**（`d=D_z+e`）。 -/
theorem card_polynomialPairWindowCount (z d e : ℕ)
    (hd : d = polynomialPairDegree F z + e) :
    polynomialPairWindowCount F z d =
      (Fintype.card F : ℕ) ^ e *
        ∏ P ∈ polynomialFinitePlaces F z,
          ((Fintype.card F : ℕ) ^ (2 * P.natDegree) - 2) := by
  rw [polynomialPairWindowCount_eq_card_points,
    card_polynomialPairWindowPoints F z d e hd, Nat.mul_comm]

theorem polynomialPairWindowCount_eq_of_degree_le (z d : ℕ)
    (hd : polynomialPairDegree F z ≤ d) :
    polynomialPairWindowCount F z d =
      (Fintype.card F : ℕ) ^ (d - polynomialPairDegree F z) *
        ∏ P ∈ polynomialFinitePlaces F z,
          ((Fintype.card F : ℕ) ^ (2 * P.natDegree) - 2) :=
  card_polynomialPairWindowCount F z d (d - polynomialPairDegree F z)
    (Nat.add_sub_of_le hd).symm

end ExactWindowCount

section EulerFactors

/-- 截断 `z` 的局部 Euler 因子乘积。 -/
noncomputable def polynomialPairEulerFactor (z : ℕ) : ℝ :=
  ∏ P ∈ polynomialFinitePlaces F z,
    (1 - 2 / (Fintype.card F : ℝ) ^ (2 * P.natDegree))

theorem one_lt_card_polynomialField : 1 < Fintype.card F :=
  Fintype.one_lt_card

theorem two_le_card_polynomialField : 2 ≤ Fintype.card F := by
  have := one_lt_card_polynomialField F
  omega

theorem natDegree_pos_of_mem_polynomialFinitePlaces {z : ℕ} {P : F[X]}
    (hP : P ∈ polynomialFinitePlaces F z) : 0 < P.natDegree := by
  have hirr := irreducible_of_mem_polynomialFinitePlaces F hP
  by_contra hdeg
  have hzero : P.natDegree = 0 := Nat.eq_zero_of_not_pos hdeg
  have hdegree : P.degree = 0 := by
    rw [Polynomial.degree_eq_natDegree hirr.ne_zero, hzero]
    rfl
  exact hirr.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.mpr hdegree)

theorem two_le_pow_two_natDegree_of_mem {z : ℕ} {P : F[X]}
    (hP : P ∈ polynomialFinitePlaces F z) :
    2 ≤ (Fintype.card F : ℕ) ^ (2 * P.natDegree) := by
  have hk := natDegree_pos_of_mem_polynomialFinitePlaces F hP
  have hq := two_le_card_polynomialField F
  have hpow : Fintype.card F ≤ Fintype.card F ^ (2 * P.natDegree) :=
    Nat.le_self_pow (by omega) _
  omega

theorem polynomialPairEulerFactor_eq_good_div_pow (z : ℕ) :
    (Nat.card (polynomialPairGoodClasses F z) : ℝ) /
        (Fintype.card F : ℝ) ^ polynomialPairDegree F z =
      polynomialPairEulerFactor F z := by
  let S := polynomialFinitePlaces F z
  let q : ℕ := Fintype.card F
  have hqreal : (q : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := F)
  rw [card_polynomialPairGoodClasses_eq_prod]
  have hden : (q : ℝ) ^ polynomialPairDegree F z =
      ∏ P ∈ S, (q : ℝ) ^ (2 * P.natDegree) := by
    rw [polynomialPairDegree, natDegree_polynomialPairModulus]
    exact (Finset.prod_pow_eq_pow_sum S (fun P => 2 * P.natDegree) (q : ℝ)).symm
  rw [hden]
  change (∏ P ∈ S, (q ^ (2 * P.natDegree) - 2 : ℕ)) /
      ∏ P ∈ S, (q : ℝ) ^ (2 * P.natDegree) = polynomialPairEulerFactor F z
  rw [show ((∏ P ∈ S, (q ^ (2 * P.natDegree) - 2) : ℕ) : ℝ) =
      ∏ P ∈ S, ((q ^ (2 * P.natDegree) - 2 : ℕ) : ℝ) by norm_cast]
  calc
    (∏ P ∈ S, ((q ^ (2 * P.natDegree) - 2 : ℕ) : ℝ)) /
        (∏ P ∈ S, (q : ℝ) ^ (2 * P.natDegree)) =
        ∏ P ∈ S, (((q ^ (2 * P.natDegree) - 2 : ℕ) : ℝ) /
          (q : ℝ) ^ (2 * P.natDegree)) := by rw [Finset.prod_div_distrib]
    _ = ∏ P ∈ S, (1 - 2 / (q : ℝ) ^ (2 * P.natDegree)) := by
      apply Finset.prod_congr rfl
      intro P hP
      have hpow := two_le_pow_two_natDegree_of_mem F hP
      have hqpow : (q : ℝ) ^ (2 * P.natDegree) ≠ 0 := by positivity
      rw [Nat.cast_sub hpow]
      have hq2 : q ^ (2 * P.natDegree) = q ^ (P.natDegree * 2) := by
        rw [Nat.mul_comm]
      rw [hq2]
      have hcastpow : ((q ^ (P.natDegree * 2) : ℕ) : ℝ) =
          (q : ℝ) ^ (P.natDegree * 2) := by norm_cast
      rw [hcastpow]
      field_simp [hqpow]
      ring
    _ = polynomialPairEulerFactor F z := by rfl

/-- 固定截断在 `d=D_z+e` 时的归一化计数恰为 `E_z`。 -/
theorem polynomialPairWindowCount_div_q_pow_eq_eulerFactor (z d e : ℕ)
    (hd : d = polynomialPairDegree F z + e) :
    (polynomialPairWindowCount F z d : ℝ) / (Fintype.card F : ℝ) ^ d =
      polynomialPairEulerFactor F z := by
  let q : ℕ := Fintype.card F
  have hqreal : (q : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := F)
  rw [card_polynomialPairWindowCount F z d e hd, hd]
  have hcast : ((q ^ e * ∏ P ∈ polynomialFinitePlaces F z,
        (q ^ (2 * P.natDegree) - 2) : ℕ) : ℝ) =
      (q : ℝ) ^ e * ((∏ P ∈ polynomialFinitePlaces F z,
        (q ^ (2 * P.natDegree) - 2) : ℕ) : ℝ) := by norm_cast
  rw [hcast, pow_add, mul_comm ((q : ℝ) ^ e),
    mul_div_mul_right _ _ (pow_ne_zero e hqreal)]
  rw [← card_polynomialPairGoodClasses_eq_prod F z]
  exact polynomialPairEulerFactor_eq_good_div_pow F z

theorem polynomialFinitePlaces_mono {z w : ℕ} (hzw : z ≤ w) :
    polynomialFinitePlaces F z ⊆ polynomialFinitePlaces F w := by
  intro P hP
  rw [mem_polynomialFinitePlaces_iff] at hP ⊢
  exact ⟨hP.1, hP.2.1, hP.2.2.trans hzw⟩

theorem polynomialPairEulerLocalFactor_nonneg {z : ℕ} {P : F[X]}
    (hP : P ∈ polynomialFinitePlaces F z) :
    0 ≤ 1 - 2 / (Fintype.card F : ℝ) ^ (2 * P.natDegree) := by
  have hpow := two_le_pow_two_natDegree_of_mem F hP
  have hpowreal : (2 : ℝ) ≤
      (Fintype.card F : ℝ) ^ (2 * P.natDegree) := by exact_mod_cast hpow
  have hpos : 0 < (Fintype.card F : ℝ) ^ (2 * P.natDegree) := by positivity
  exact sub_nonneg.mpr ((div_le_one hpos).mpr hpowreal)

theorem polynomialPairEulerLocalFactor_le_one {z : ℕ} {P : F[X]}
    (hP : P ∈ polynomialFinitePlaces F z) :
    1 - 2 / (Fintype.card F : ℝ) ^ (2 * P.natDegree) ≤ 1 := by
  have hpos : 0 ≤ 2 / (Fintype.card F : ℝ) ^ (2 * P.natDegree) := by positivity
  linarith

theorem polynomialPairEulerFactor_nonneg (z : ℕ) :
    0 ≤ polynomialPairEulerFactor F z := by
  apply Finset.prod_nonneg
  intro P hP
  exact polynomialPairEulerLocalFactor_nonneg F hP

theorem polynomialPairEulerFactor_le_one (z : ℕ) :
    polynomialPairEulerFactor F z ≤ 1 := by
  apply Finset.prod_le_one₀
  · intro P hP
    exact polynomialPairEulerLocalFactor_nonneg F hP
  · intro P hP
    exact polynomialPairEulerLocalFactor_le_one F hP

theorem polynomialPairEulerFactor_antitone :
    Antitone (polynomialPairEulerFactor F) := by
  intro z w hzw
  apply Finset.prod_le_prod_of_subset_of_le_one₀
    (polynomialFinitePlaces_mono F hzw)
  · intro P hP
    exact polynomialPairEulerLocalFactor_nonneg F hP
  · intro P hP _hnot
    exact polynomialPairEulerLocalFactor_le_one F hP

/-- 函数域 Euler 乘积定义为单调有限截断的下确界。 -/
noncomputable def polynomialPairEulerProduct : ℝ :=
  ⨅ z : ℕ, polynomialPairEulerFactor F z

theorem bddBelow_range_polynomialPairEulerFactor :
    BddBelow (Set.range (polynomialPairEulerFactor F)) := by
  refine ⟨0, ?_⟩
  rintro x ⟨z, rfl⟩
  exact polynomialPairEulerFactor_nonneg F z

theorem tendsto_polynomialPairEulerFactor_atTop :
    Filter.Tendsto (polynomialPairEulerFactor F) Filter.atTop
      (nhds (polynomialPairEulerProduct F)) :=
  tendsto_atTop_ciInf (polynomialPairEulerFactor_antitone F)
    (bddBelow_range_polynomialPairEulerFactor F)

theorem polynomialPairEulerProduct_le_factor (z : ℕ) :
    polynomialPairEulerProduct F ≤ polynomialPairEulerFactor F z :=
  ciInf_le (bddBelow_range_polynomialPairEulerFactor F) z

end EulerFactors

section RealSquarefreePairs

/-- 真实相邻平方自由对计数：整个次数盒，不用首一限制。 -/
def polynomialSquarefreePairCount (d : ℕ) : ℕ :=
  (Finset.univ.filter (fun f : Polynomial.degreeLT F d =>
    Squarefree (f : F[X]) ∧ Squarefree ((f : F[X]) + 1))).card

/-- `f↦f+1` 是正次数盒的等价。 -/
noncomputable def polynomialDegreeLTAddOneEquiv (d : ℕ) (hd : 0 < d) :
    Polynomial.degreeLT F d ≃ Polynomial.degreeLT F d where
  toFun f := ⟨(f : F[X]) + 1, Polynomial.mem_degreeLT.mpr (by
    have hf := Polynomial.mem_degreeLT.mp f.2
    have h1 : (1 : F[X]).degree < (d : WithBot ℕ) := by
      rw [Polynomial.degree_one]
      exact WithBot.coe_lt_coe.mpr hd
    exact (Polynomial.degree_add_le _ _).trans_lt (max_lt hf h1))⟩
  invFun f := ⟨(f : F[X]) - 1, Polynomial.mem_degreeLT.mpr (by
    have hf := Polynomial.mem_degreeLT.mp f.2
    have h1 : (-(1 : F[X])).degree < (d : WithBot ℕ) := by
      rw [Polynomial.degree_neg, Polynomial.degree_one]
      exact WithBot.coe_lt_coe.mpr hd
    rw [sub_eq_add_neg]
    exact (Polynomial.degree_add_le _ _).trans_lt (max_lt hf h1))⟩
  left_inv f := by apply Subtype.ext; ring
  right_inv f := by apply Subtype.ext; ring

/-- `f+1` 一侧的大素数平方坏点并集，由 `f` 一侧平移得到。 -/
noncomputable def polynomialLargeShiftedSquareBadUnion (z d : ℕ) (hd : 0 < d) :
    Finset (Polynomial.degreeLT F d) :=
  (polynomialLargeSquareBadUnion F z d).image
    (polynomialDegreeLTAddOneEquiv F d hd).symm.toEmbedding

theorem card_polynomialLargeShiftedSquareBadUnion (z d : ℕ) (hd : 0 < d) :
    (polynomialLargeShiftedSquareBadUnion F z d hd).card =
      (polynomialLargeSquareBadUnion F z d).card :=
  Finset.card_image_of_injective _
    (polynomialDegreeLTAddOneEquiv F d hd).symm.injective

/-- 非零 `g` 的不可约平方因子给出一个活跃的首一大素位。 -/
theorem exists_largePrime_of_not_squarefree {z d : ℕ} {g : F[X]}
    (hg0 : g ≠ 0) (hgd : g.degree < (d : WithBot ℕ))
    (hnsf : ¬ Squarefree g) (hsmall : ∀ P ∈ polynomialFinitePlaces F z, ¬ P ^ 2 ∣ g) :
    ∃ P ∈ polynomialLargePrimes F z d, P ^ 2 ∣ g := by
  have hnot : ¬ ∀ x : F[X], Irreducible x → ¬ x * x ∣ g :=
    (squarefree_iff_irreducible_sq_not_dvd_of_ne_zero hg0).not.mp hnsf
  push Not at hnot
  obtain ⟨P, hirr, hPmul⟩ := hnot
  have hPdvd : P ^ 2 ∣ g := by simpa only [pow_two] using hPmul
  let c : F := P.leadingCoeff
  have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hirr.ne_zero
  let Q : F[X] := C c⁻¹ * P
  have hQmonic : Q.Monic := by
    change (C c⁻¹ * P).Monic
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hc]
  have hQirr : Irreducible Q := by
    have hCunit : IsUnit (C c⁻¹ : F[X]) :=
      Polynomial.isUnit_C.mpr (Units.mk0 c⁻¹ (inv_ne_zero hc)).isUnit
    exact (associated_unit_mul_left P (C c⁻¹) hCunit).symm.irreducible hirr
  have hQ0 : Q ≠ 0 := hQmonic.ne_zero
  have hQdeg : Q.natDegree = P.natDegree := by
    dsimp [Q]
    rw [Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr (inv_ne_zero hc)) hirr.ne_zero,
      Polynomial.natDegree_C, zero_add]
  have hQassoc : Associated Q P := associated_unit_mul_left P (C c⁻¹)
    (Polynomial.isUnit_C.mpr (Units.mk0 c⁻¹ (inv_ne_zero hc)).isUnit)
  have hQsqassoc : Associated (Q ^ 2) (P ^ 2) := by
    rw [pow_two, pow_two]
    exact hQassoc.mul_mul hQassoc
  have hQsqdvd : Q ^ 2 ∣ g := (hQsqassoc.dvd_iff_dvd_left).mpr hPdvd
  have hle := Polynomial.natDegree_le_of_dvd hQsqdvd hg0
  have hPdeg : 2 * Q.natDegree ≤ g.natDegree := by
    rwa [Polynomial.natDegree_pow] at hle
  have hgnat : g.natDegree < d :=
    (Polynomial.natDegree_lt_iff_degree_lt hg0).mpr hgd
  have hact : 2 * Q.natDegree < d := by omega
  have hzp : z < Q.natDegree := by
    by_contra hzle
    have hmem : Q ∈ polynomialFinitePlaces F z := by
      rw [mem_polynomialFinitePlaces_iff]
      exact ⟨hQmonic, hQirr, not_lt.mp hzle⟩
    exact hsmall Q hmem hQsqdvd
  have hkhalf : Q.natDegree ≤ d / 2 := by
    exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)
  have hkwin : Q.natDegree ∈ polynomialDegreeWindow z d := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hzp, hkhalf⟩, hact⟩
  have hQdegree : Q ∈ polynomialDegreeFinset F Q.natDegree :=
    mem_polynomialDegreeFinset_of_natDegree_eq F rfl
  exact ⟨Q, Finset.mem_biUnion.mpr ⟨Q.natDegree, hkwin,
    Finset.mem_filter.mpr ⟨hQdegree, hQirr⟩⟩, hQsqdvd⟩

/-- 真实平方自由对通过所有小素位筛选。 -/
theorem polynomialSquarefreePair_avoids (z : ℕ) {f : F[X]}
    (hsf : Squarefree f ∧ Squarefree (f + 1)) : polynomialPairAvoids F z f := by
  intro P hP
  have hirr := irreducible_of_mem_polynomialFinitePlaces F hP
  have hf0 := hsf.1.ne_zero
  have hf10 := hsf.2.ne_zero
  exact ⟨by simpa only [pow_two] using
      (squarefree_iff_irreducible_sq_not_dvd_of_ne_zero hf0).mp hsf.1 P hirr,
    by simpa only [pow_two] using
      (squarefree_iff_irreducible_sq_not_dvd_of_ne_zero hf10).mp hsf.2 P hirr⟩

/-- 真实集合包含于有限窗口集合。 -/
theorem polynomialSquarefreePairCount_le_window (z d : ℕ) :
    polynomialSquarefreePairCount F d ≤ polynomialPairWindowCount F z d := by
  apply Finset.card_le_card
  intro f hf
  simp only [polynomialSquarefreePairCount, Finset.mem_filter] at hf
  exact Finset.mem_filter.mpr ⟨hf.1, polynomialSquarefreePair_avoids F z hf.2⟩

/-- 两个零点例外：`f=0` 与 `f=-1`。 -/
noncomputable def polynomialPairExceptionPoints (d : ℕ) (hd : 0 < d) :
    Finset (Polynomial.degreeLT F d) :=
  {0, (polynomialDegreeLTAddOneEquiv F d hd).symm 0}

theorem card_polynomialPairExceptionPoints_le_two (d : ℕ) (hd : 0 < d) :
    (polynomialPairExceptionPoints F d hd).card ≤ 2 := by
  rw [polynomialPairExceptionPoints]
  exact (Finset.card_insert_le _ _).trans (by simp)

/-- 窗口好点但非真实平方自由对，必落在两个例外或双侧大素位并集中。 -/
theorem polynomial_window_sdiff_real_subset_exceptions_union (z d : ℕ) (hd : 0 < d) :
    let W := (Finset.univ.filter (fun f : Polynomial.degreeLT F d =>
      polynomialPairAvoids F z (f : F[X])))
    let T := (Finset.univ.filter (fun f : Polynomial.degreeLT F d =>
      Squarefree (f : F[X]) ∧ Squarefree ((f : F[X]) + 1)))
    W \ T ⊆ polynomialPairExceptionPoints F d hd ∪
      polynomialLargeSquareBadUnion F z d ∪
        polynomialLargeShiftedSquareBadUnion F z d hd := by
  dsimp only
  intro f hf
  change f ∈ (Finset.univ.filter (fun x : Polynomial.degreeLT F d =>
      polynomialPairAvoids F z (x : F[X]))) \
    (Finset.univ.filter (fun x : Polynomial.degreeLT F d =>
      Squarefree (x : F[X]) ∧ Squarefree ((x : F[X]) + 1))) at hf
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hf
  have hnotsf : ¬(Squarefree (f : F[X]) ∧ Squarefree ((f : F[X]) + 1)) := by
    intro hsf
    exact hf.2 hsf
  by_cases hf0 : (f : F[X]) = 0
  · have hzero : f = 0 := Subtype.ext hf0
    apply Finset.mem_union_left
    apply Finset.mem_union_left
    rw [hzero]
    exact Finset.mem_insert_self _ _
  · by_cases hf1 : (f : F[X]) + 1 = 0
    · apply Finset.mem_union_left
      apply Finset.mem_union_left
      have hfeq : f = (polynomialDegreeLTAddOneEquiv F d hd).symm 0 := by
        let e := polynomialDegreeLTAddOneEquiv F d hd
        have hef : e f = 0 := by
          apply Subtype.ext
          exact hf1
        exact e.injective (hef.trans (e.apply_symm_apply 0).symm)
      rw [hfeq]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · have hdeg1 : ((f : F[X]) + 1).degree < (d : WithBot ℕ) := by
        have hfdeg := Polynomial.mem_degreeLT.mp f.2
        have h1 : (1 : F[X]).degree < (d : WithBot ℕ) := by
          rw [Polynomial.degree_one]
          exact WithBot.coe_lt_coe.mpr hd
        exact (Polynomial.degree_add_le _ _).trans_lt (max_lt hfdeg h1)
      rcases not_and_or.mp hnotsf with hnsf | hnsf1
      · obtain ⟨P, hPbig, hPdvd⟩ := exists_largePrime_of_not_squarefree F hf0
          (Polynomial.mem_degreeLT.mp f.2) hnsf (fun P hP => (hf.1 P hP).1)
        apply Finset.mem_union_left
        apply Finset.mem_union_right
        exact Finset.mem_biUnion.mpr ⟨P, hPbig,
          Finset.mem_filter.mpr ⟨Finset.mem_univ f, hPdvd⟩⟩
      · obtain ⟨P, hPbig, hPdvd⟩ := exists_largePrime_of_not_squarefree F hf1
          hdeg1 hnsf1 (fun P hP => (hf.1 P hP).2)
        apply Finset.mem_union_right
        let e := polynomialDegreeLTAddOneEquiv F d hd
        have hfeq : f = e.symm (e f) := (e.symm_apply_apply f).symm
        rw [hfeq]
        apply Finset.mem_image.mpr
        refine ⟨e f, Finset.mem_biUnion.mpr ⟨P, hPbig,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPdvd⟩⟩, ?_⟩
        rfl

end RealSquarefreePairs

section TailEstimate

/-- 几何尾和的逐项裂项不等式，`q≥2`。 -/
theorem polynomial_geom_term_le_telescope (q k : ℕ) (hq : 2 ≤ q) (hk : 1 ≤ k) :
    (q : ℝ) / (q : ℝ) ^ k ≤
      2 / (q : ℝ) ^ (k - 1) - 2 / (q : ℝ) ^ k := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hq)
  have hk1 : k = (k - 1) + 1 := by omega
  have hden : (q : ℝ) ^ k = (q : ℝ) ^ (k - 1) * q := by
    conv_lhs => rw [hk1]
    rw [pow_succ]
  rw [hden]
  have hprev : 0 < (q : ℝ) ^ (k - 1) := pow_pos hqpos _
  field_simp [hprev.ne', hqpos.ne']
  have hqreal : (2 : ℝ) ≤ q := by exact_mod_cast hq
  nlinarith

/-- 任意自然数有限集上的几何和不超过 `2/q^z`。 -/
theorem sum_polynomial_geom_le (q z : ℕ) (hq : 2 ≤ q) (s : Finset ℕ)
    (hs : ∀ k ∈ s, z < k) :
    ∑ k ∈ s, (q : ℝ) / (q : ℝ) ^ k ≤ 2 / (q : ℝ) ^ z := by
  classical
  by_cases hsempty : s = ∅
  · subst s
    simp only [Finset.sum_empty]
    positivity
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hq)
  obtain ⟨k₀, hk₀⟩ := Finset.nonempty_iff_ne_empty.mpr hsempty
  have hzsup : z < s.sup id :=
    (hs k₀ hk₀).trans_le (Finset.le_sup (f := id) hk₀)
  let N := s.sup id - z
  have hNsup : z + N = s.sup id := by omega
  have hNpos : 0 < N := by omega
  let a : ℕ → ℝ := fun k => 2 / (q : ℝ) ^ (k - 1)
  let b : ℕ → ℝ := fun k => 2 / (q : ℝ) ^ k
  have hterm : ∀ k ∈ s, (q : ℝ) / (q : ℝ) ^ k ≤ a k - b k := by
    intro k hk
    exact polynomial_geom_term_le_telescope q k hq (Nat.one_le_of_lt (hs k hk))
  have hsum : ∑ k ∈ s, (q : ℝ) / (q : ℝ) ^ k ≤ ∑ k ∈ s, (a k - b k) :=
    Finset.sum_le_sum hterm
  have hpair : ∑ k ∈ s, (a k - b k) ≤
      ∑ k ∈ Finset.Ico (z + 1) (s.sup id + 1), (a k - b k) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      exact Finset.mem_Ico.mpr ⟨Nat.succ_le_of_lt (hs k hk),
        Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)⟩
    · intro k hkIco _hnot
      have hk1 : 1 ≤ k := by
        have hzk : z + 1 ≤ k := (Finset.mem_Ico.mp hkIco).1
        omega
      have hkq : (q : ℝ) ^ (k - 1) ≤ (q : ℝ) ^ k := by
        rw [show k = (k - 1) + 1 by omega, pow_succ]
        exact le_mul_of_one_le_right (pow_nonneg hqpos.le _)
          (by exact_mod_cast (one_le_two.trans hq))
      have hkpos : 0 < (q : ℝ) ^ (k - 1) := pow_pos hqpos _
      have hkpos' : 0 < (q : ℝ) ^ k := pow_pos hqpos _
      exact sub_nonneg.mpr (div_le_div_of_nonneg_left (by norm_num) hkpos hkq)
  have htele_range : ∀ n : ℕ,
      ∑ j ∈ Finset.range n,
          (2 / (q : ℝ) ^ (z + j) - 2 / (q : ℝ) ^ (z + j + 1)) =
        2 / (q : ℝ) ^ z - 2 / (q : ℝ) ^ (z + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have hpow : z + (n + 1) = z + n + 1 := by omega
      rw [hpow]
      ring
  have hreindex : ∑ k ∈ Finset.Ico (z + 1) (s.sup id + 1), (a k - b k) =
      ∑ j ∈ Finset.range N,
        (2 / (q : ℝ) ^ (z + j) - 2 / (q : ℝ) ^ (z + j + 1)) := by
    rw [Finset.sum_Ico_eq_sum_range]
    have hlen : s.sup id + 1 - (z + 1) = N := by omega
    rw [hlen]
    apply Finset.sum_congr rfl
    intro j _hj
    have hk : z + 1 + j - 1 = z + j := by omega
    have hk' : z + 1 + j = z + j + 1 := by omega
    simp only [a, b]
    rw [hk, hk']
  have htelescope := hreindex.trans (htele_range N)
  calc
    _ ≤ ∑ k ∈ s, (a k - b k) := hsum
    _ ≤ ∑ k ∈ Finset.Ico (z + 1) (s.sup id + 1), (a k - b k) := hpair
    _ = 2 / (q : ℝ) ^ z - 2 / (q : ℝ) ^ (z + N) := htelescope
    _ ≤ 2 / (q : ℝ) ^ z := by
      have hnonneg : 0 ≤ 2 / (q : ℝ) ^ (z + N) := by positivity
      linarith

/-- 现有大素位并集的归一化基数不超过 `2/q^z`。 -/
theorem card_polynomialLargeSquareBadUnion_div_le_two_div_pow
    (z d : ℕ) :
    ((polynomialLargeSquareBadUnion F z d).card : ℝ) / (Fintype.card F : ℝ) ^ d ≤
      2 / (Fintype.card F : ℝ) ^ z := by
  exact (card_polynomialLargeSquareBadUnion_div_le F z d).trans
    (sum_polynomial_geom_le (Fintype.card F) z (two_le_card_polynomialField F)
      (polynomialDegreeWindow z d) (fun k hk => (Finset.mem_Ioc.mp
        (Finset.mem_filter.mp hk).1).1))

/-- 窗口与真实集合的基数差至多为例外与双侧尾项之和。 -/
theorem polynomialWindowCount_sub_real_le (z d : ℕ) (hd : 0 < d) :
    polynomialPairWindowCount F z d - polynomialSquarefreePairCount F d ≤
      2 + 2 * (polynomialLargeSquareBadUnion F z d).card := by
  let W := Finset.univ.filter (fun f : Polynomial.degreeLT F d =>
    polynomialPairAvoids F z (f : F[X]))
  let T := Finset.univ.filter (fun f : Polynomial.degreeLT F d =>
    Squarefree (f : F[X]) ∧ Squarefree ((f : F[X]) + 1))
  have hTW : T ⊆ W := by
    intro f hf
    simp only [T, W, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    exact polynomialSquarefreePair_avoids F z hf
  have hcard : W.card - T.card = (W \ T).card :=
    (Finset.card_sdiff_of_subset hTW).symm
  have hsub := polynomial_window_sdiff_real_subset_exceptions_union F z d hd
  have hle := Finset.card_le_card hsub
  let A := polynomialPairExceptionPoints F d hd
  let B := polynomialLargeSquareBadUnion F z d
  let C := polynomialLargeShiftedSquareBadUnion F z d hd
  have hunion : (polynomialPairExceptionPoints F d hd ∪
      polynomialLargeSquareBadUnion F z d ∪
      polynomialLargeShiftedSquareBadUnion F z d hd).card ≤
      (polynomialPairExceptionPoints F d hd).card +
        (polynomialLargeSquareBadUnion F z d).card +
        (polynomialLargeShiftedSquareBadUnion F z d hd).card := by
    calc
      (A ∪ B ∪ C).card ≤ (A ∪ B).card + C.card := Finset.card_union_le _ _
      _ ≤ A.card + B.card + C.card := by
        have hab := Finset.card_union_le A B
        omega
  have hex := card_polynomialPairExceptionPoints_le_two F d hd
  have hshift := card_polynomialLargeShiftedSquareBadUnion F z d hd
  change W.card - T.card ≤ 2 + 2 * (polynomialLargeSquareBadUnion F z d).card
  rw [hcard]
  calc
    (W \ T).card ≤ _ := hle
    _ ≤ _ := hunion
    _ ≤ 2 + (polynomialLargeSquareBadUnion F z d).card +
        (polynomialLargeShiftedSquareBadUnion F z d hd).card := by omega
    _ = 2 + 2 * (polynomialLargeSquareBadUnion F z d).card := by
      rw [hshift]
      ring

/-- **固定截断的统一误差估计**：主项精确，剩余仅零点与双侧大素位。 -/
theorem polynomialPairCount_div_q_pow_close_eulerFactor
    (z d : ℕ) (hdpos : 0 < d) (hd : polynomialPairDegree F z ≤ d) :
    |(polynomialSquarefreePairCount F d : ℝ) / (Fintype.card F : ℝ) ^ d -
        polynomialPairEulerFactor F z| ≤
      2 / (Fintype.card F : ℝ) ^ d + 4 / (Fintype.card F : ℝ) ^ z := by
  let q : ℕ := Fintype.card F
  have hqpos : (0 : ℝ) < q := by exact_mod_cast Fintype.card_pos (α := F)
  have hqpow : 0 < (q : ℝ) ^ d := pow_pos hqpos d
  have hCW := polynomialSquarefreePairCount_le_window F z d
  have hdiff := polynomialWindowCount_sub_real_le F z d hdpos
  have hsub : ((polynomialPairWindowCount F z d -
        polynomialSquarefreePairCount F d : ℕ) : ℝ) =
      (polynomialPairWindowCount F z d : ℝ) -
        (polynomialSquarefreePairCount F d : ℝ) := Nat.cast_sub hCW
  have hdiff' : (polynomialPairWindowCount F z d : ℝ) -
      (polynomialSquarefreePairCount F d : ℝ) ≤
      2 + 2 * ((polynomialLargeSquareBadUnion F z d).card : ℝ) := by
    rw [← hsub]
    exact_mod_cast hdiff
  have hreal_le : (polynomialPairWindowCount F z d : ℝ) / (q : ℝ) ^ d -
      (polynomialSquarefreePairCount F d : ℝ) / (q : ℝ) ^ d ≤
      2 / (q : ℝ) ^ d + 4 / (q : ℝ) ^ z := by
    rw [← sub_div]
    calc
      _ ≤ (2 + 2 * (polynomialLargeSquareBadUnion F z d).card) / (q : ℝ) ^ d :=
        div_le_div_of_nonneg_right hdiff' hqpow.le
      _ = 2 / (q : ℝ) ^ d +
          2 * ((polynomialLargeSquareBadUnion F z d).card : ℝ) / (q : ℝ) ^ d := by
        rw [add_div]
      _ ≤ 2 / (q : ℝ) ^ d + 2 * (2 / (q : ℝ) ^ z) := by
        have htail := card_polynomialLargeSquareBadUnion_div_le_two_div_pow F z d
        change ((polynomialLargeSquareBadUnion F z d).card : ℝ) / (q : ℝ) ^ d ≤
          2 / (q : ℝ) ^ z at htail
        have htwo : 2 * ((polynomialLargeSquareBadUnion F z d).card : ℝ) / (q : ℝ) ^ d =
            2 * (((polynomialLargeSquareBadUnion F z d).card : ℝ) / (q : ℝ) ^ d) := by
          ring
        rw [htwo]
        linarith
      _ = 2 / (q : ℝ) ^ d + 4 / (q : ℝ) ^ z := by ring
  have hdEq : d = polynomialPairDegree F z + (d - polynomialPairDegree F z) := by omega
  have hwin : (polynomialPairWindowCount F z d : ℝ) / (q : ℝ) ^ d =
      polynomialPairEulerFactor F z := by
    exact polynomialPairWindowCount_div_q_pow_eq_eulerFactor F z d
      (d - polynomialPairDegree F z) hdEq
  have hnonpos : (polynomialSquarefreePairCount F d : ℝ) / (q : ℝ) ^ d -
      polynomialPairEulerFactor F z ≤ 0 := by
    rw [← hwin, sub_nonpos]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hCW) hqpow.le
  rw [abs_of_nonpos hnonpos]
  rw [hwin] at hreal_le
  linarith

end TailEstimate

section NaturalDensity

open scoped Topology

theorem tendsto_two_div_q_pow_atTop_zero :
    Filter.Tendsto (fun z : ℕ => 2 / (Fintype.card F : ℝ) ^ z)
      Filter.atTop (nhds 0) := by
  have hq : 1 < (Fintype.card F : ℝ) := by
    exact_mod_cast one_lt_card_polynomialField F
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    (show (1 : ℝ) / Fintype.card F < 1 by
      rw [div_lt_one (by positivity)]
      exact hq)
  have heq : (fun z : ℕ => 2 / (Fintype.card F : ℝ) ^ z) =
      fun z => 2 * ((1 : ℝ) / Fintype.card F) ^ z := by
    funext z
    rw [one_div_pow]
    ring
  rw [heq]
  simpa only [mul_zero] using hpow.const_mul 2

theorem eventually_polynomial_count_close_eulerProduct
    {ε : ℝ} (hε : 0 < ε) :
    ∃ z : ℕ, ∀ᶠ d in Filter.atTop,
      |(polynomialSquarefreePairCount F d : ℝ) / (Fintype.card F : ℝ) ^ d -
        polynomialPairEulerProduct F| < ε := by
  obtain ⟨z₀, hz₀⟩ := Metric.tendsto_atTop.mp
    (tendsto_polynomialPairEulerFactor_atTop F) (ε / 6) (by positivity)
  obtain ⟨z₁, hz₁⟩ := Metric.tendsto_atTop.mp
    (tendsto_two_div_q_pow_atTop_zero F) (ε / 6) (by positivity)
  let z := max z₀ z₁
  have hz₀' : z₀ ≤ z := le_max_left _ _
  have hz₁' : z₁ ≤ z := le_max_right _ _
  have hE : |polynomialPairEulerFactor F z - polynomialPairEulerProduct F| < ε / 6 := by
    have h := hz₀ z hz₀'
    simpa only [Real.dist_eq] using h
  have htail : 2 / (Fintype.card F : ℝ) ^ z < ε / 6 := by
    have h := hz₁ z hz₁'
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  have hd_small : Filter.Tendsto (fun d : ℕ =>
      2 / (Fintype.card F : ℝ) ^ d) Filter.atTop (nhds 0) :=
    tendsto_two_div_q_pow_atTop_zero F
  obtain ⟨d₀, hd₀⟩ := Metric.tendsto_atTop.mp hd_small (ε / 6) (by positivity)
  refine ⟨z, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (max d₀ (max 1 (polynomialPairDegree F z)))]
    with d hd
  have hd₀' : d₀ ≤ d := le_trans (le_max_left _ _) hd
  have hdpos : 0 < d := by
    have : 1 ≤ d := le_trans (le_max_left 1 (polynomialPairDegree F z))
      (le_trans (le_max_right d₀ (max 1 (polynomialPairDegree F z))) hd)
    omega
  have hdD : polynomialPairDegree F z ≤ d :=
    le_trans (le_max_right 1 (polynomialPairDegree F z))
      (le_trans (le_max_right d₀ (max 1 (polynomialPairDegree F z))) hd)
  have hsmall : 2 / (Fintype.card F : ℝ) ^ d < ε / 6 := by
    have h := hd₀ d hd₀'
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  have hclose := polynomialPairCount_div_q_pow_close_eulerFactor F z d hdpos hdD
  calc
    |(polynomialSquarefreePairCount F d : ℝ) / (Fintype.card F : ℝ) ^ d -
        polynomialPairEulerProduct F| ≤
      |(polynomialSquarefreePairCount F d : ℝ) / (Fintype.card F : ℝ) ^ d -
        polynomialPairEulerFactor F z| +
      |polynomialPairEulerFactor F z - polynomialPairEulerProduct F| := abs_sub_le _ _ _
    _ ≤ (2 / (Fintype.card F : ℝ) ^ d + 4 / (Fintype.card F : ℝ) ^ z) +
        ε / 6 := add_le_add hclose (le_of_lt hE)
    _ < ε := by
      have h4eq : 4 / (Fintype.card F : ℝ) ^ z =
          2 * (2 / (Fintype.card F : ℝ) ^ z) := by ring
      rw [h4eq]
      linarith

/-- **`F_q[T]` 上相邻真实平方自由对的完整自然密度定理。** -/
theorem tendsto_polynomialSquarefreePairCount_div_q_pow :
    Filter.Tendsto (fun d : ℕ =>
      (polynomialSquarefreePairCount F d : ℝ) / (Fintype.card F : ℝ) ^ d)
      Filter.atTop (nhds (polynomialPairEulerProduct F)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨z, hevent⟩ := eventually_polynomial_count_close_eulerProduct F hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hevent
  exact ⟨N, fun d hd => by
    have h := hN d hd
    simpa only [Real.dist_eq] using h⟩

/-- 自然密度等于有限 Euler 因子的单调下确界。 -/
theorem polynomialSquarefreePair_naturalDensity_eq_eulerProduct :
    Filter.Tendsto (fun d : ℕ =>
      (polynomialSquarefreePairCount F d : ℝ) / (Fintype.card F : ℝ) ^ d)
      Filter.atTop (nhds (⨅ z : ℕ, polynomialPairEulerFactor F z)) :=
  tendsto_polynomialSquarefreePairCount_div_q_pow F

end NaturalDensity

section SmallExample

open scoped Topology

/-- `F₂[T]` 在截断 `z=1` 处恰有两个一次素位 `X` 与 `X+1`。 -/
theorem polynomialFinitePlaces_zmod_two_one :
    polynomialFinitePlaces (ZMod 2) 1 = {X, X + 1} := by
  apply Finset.ext
  intro P
  rw [mem_polynomialFinitePlaces_iff]
  constructor
  · rintro ⟨hm, hirr, hdeg⟩
    have hpos : 0 < P.natDegree := by
      by_contra hzero
      have h0 : P.natDegree = 0 := Nat.eq_zero_of_not_pos hzero
      have hd0 : P.degree = 0 := by
        rw [degree_eq_natDegree hirr.ne_zero, h0]
        rfl
      exact hirr.not_isUnit (isUnit_iff_degree_eq_zero.mpr hd0)
    have hdeg1 : P.natDegree = 1 := by omega
    have heq := Polynomial.eq_X_add_C_of_natDegree_le_one
      (R := ZMod 2) (p := P) (by omega)
    have hc : P.coeff 1 = 1 := by
      have hm' : P.leadingCoeff = 1 := hm
      rw [Polynomial.leadingCoeff, hdeg1] at hm'
      exact hm'
    rw [heq, hc, C_1, one_mul]
    have hb : P.coeff 0 = 0 ∨ P.coeff 0 = 1 := by
      match P.coeff 0 with
      | 0 => exact Or.inl rfl
      | 1 => exact Or.inr rfl
    rcases hb with hb | hb
    · rw [hb]
      simp
    · rw [hb]
      simp
  · intro hP
    rw [Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl
    · exact ⟨monic_X, irreducible_X, by simp⟩
    · have hirr : Irreducible (X + C (1 : ZMod 2)) := by
        have h := irreducible_X_sub_C (1 : ZMod 2)
        simpa only [sub_eq_add_neg, CharTwo.neg_eq] using h
      exact ⟨by simpa only [C_1] using monic_X_add_C (1 : ZMod 2),
        by simpa only [C_1] using hirr, by simp⟩

theorem polynomialPairDegree_zmod_two_one :
    polynomialPairDegree (ZMod 2) 1 = 4 := by
  rw [polynomialPairDegree, natDegree_polynomialPairModulus,
    polynomialFinitePlaces_zmod_two_one]
  simp [Finset.sum_insert, natDegree_X, natDegree_X_add_C]

theorem card_polynomialPairGoodClasses_zmod_two_one :
    Nat.card (polynomialPairGoodClasses (ZMod 2) 1) = 4 := by
  rw [card_polynomialPairGoodClasses_eq_prod, polynomialFinitePlaces_zmod_two_one]
  simp [Finset.prod_insert, natDegree_X, natDegree_X_add_C]

/-- 精确小例：`d=D₁=4` 时次数盒共 `16` 个多项式，其中 `4` 个通过有限筛。 -/
theorem polynomialPairWindowCount_zmod_two_one_four :
    polynomialPairWindowCount (ZMod 2) 1 4 = 4 := by
  rw [card_polynomialPairWindowCount (F := ZMod 2) (z := 1) (d := 4) (e := 0) (by
    rw [polynomialPairDegree_zmod_two_one])]
  rw [polynomialFinitePlaces_zmod_two_one]
  norm_num [Finset.prod_insert, natDegree_X, natDegree_X_add_C]

/-- `F₂` 的 `z=1` Euler 因子为 `(1-2/4)^2=1/4`。 -/
theorem polynomialPairEulerFactor_zmod_two_one :
    polynomialPairEulerFactor (ZMod 2) 1 = 1 / 4 := by
  rw [polynomialPairEulerFactor, polynomialFinitePlaces_zmod_two_one]
  norm_num [Finset.prod_insert, natDegree_X, natDegree_X_add_C]

end SmallExample

end

end FormalDerivativeElementary
