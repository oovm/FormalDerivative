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

end

end FormalDerivativeElementary
