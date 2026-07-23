import FormalDerivativeRiemann.FunctionFieldZetaEulerGeneral
import FormalDerivativeRiemann.PlaceResiduePoints
import FormalDerivativeRiemann.FunctionFieldZetaEulerClosedForm
import FormalDerivativeRiemann.FunctionFieldZetaEulerRH
import FormalDerivative.Algebra.FunctionFieldRatFuncMasonInfinity
import FormalDerivative.Algebra.FunctionFieldRatFuncPlace
import FormalDerivativeRiemann.EulerProductP1
import FormalDerivativeRiemann.ZetaClosedForm

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 800000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 有理函数域的全位置计数

`P¹` 的无穷远图中，`X⁻¹ = 0` 上方只有一个位置，且其次数为 1。
本文件先给出这部分计数；有限位置与首一不可约多项式的双射随后接入。
-/

namespace FormalDerivativeRiemann
namespace GeneralFunctionField

open Polynomial IsDedekindDomain FormalDerivative Submodule.IsPrincipal FunctionField
open PowerSeries
open scoped Polynomial RatFunc nonZeroDivisors

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

/-- `P¹` 的真正无穷远位置唯一。 -/
theorem eq_infinityPlace_of_mem_infinityZero
    {n : ℕ} {Q : InfinityPlace F (RatFunc F)}
    (hQ : Q ∈ infinityZeroPlacesOfDegree F (RatFunc F) n) :
    Q = infinityPlace F :=
  eq_infinityPlace_of_mem_primesOver hQ.1

/-- `P¹` 的无穷远位置次数为 1。 -/
theorem infinityZeroPlacesOfDegree_eq_empty_of_ne_one {n : ℕ} (hn : n ≠ 1) :
    infinityZeroPlacesOfDegree F (RatFunc F) n = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro Q hQ
  have hQeq : Q = infinityPlace F := eq_infinityPlace_of_mem_infinityZero F hQ
  have hdeg : infinityDegree F (RatFunc F) Q = 1 := by
    rw [hQeq, infinityDegree_infinityPlace]
  exact hn (hQ.2.symm.trans hdeg)

/-- `n ≠ 1` 时没有无穷远位置。 -/
theorem isEmpty_infinityZeroPlacesOfDegree_of_ne_one {n : ℕ} (hn : n ≠ 1) :
    IsEmpty (infinityZeroPlacesOfDegree F (RatFunc F) n) := by
  refine ⟨fun Q => ?_⟩
  have hQeq : (Q : InfinityPlace F (RatFunc F)) = infinityPlace F :=
    eq_infinityPlace_of_mem_infinityZero F Q.2
  have hdeg : infinityDegree F (RatFunc F) (Q : InfinityPlace F (RatFunc F)) = 1 := by
    rw [hQeq, infinityDegree_infinityPlace]
  exact hn (Q.2.2.symm.trans hdeg)

/-- `n = 1` 时无穷远位置类型恰有一个元素。 -/
noncomputable instance uniqueInfinityZeroPlacesOfDegree_one :
    Unique (infinityZeroPlacesOfDegree F (RatFunc F) 1) where
  default := ⟨infinityPlace F, infinityPlace_mem_primesOver, infinityDegree_infinityPlace F⟩
  uniq Q := by
    apply Subtype.ext
    exact eq_infinityPlace_of_mem_infinityZero F Q.2

theorem card_infinityZeroPlacesOfDegree (n : ℕ) :
    Fintype.card (infinityZeroPlacesOfDegree F (RatFunc F) n) = if n = 1 then 1 else 0 := by
  by_cases hn : n = 1
  · subst n
    rw [if_pos rfl]
    exact Fintype.card_unique
  · rw [if_neg hn]
    haveI : IsEmpty (infinityZeroPlacesOfDegree F (RatFunc F) n) :=
      isEmpty_infinityZeroPlacesOfDegree_of_ne_one F hn
    exact Fintype.card_of_isEmpty

/-- `ratFuncIntegersEquiv` 是 `F`-代数同构。 -/
noncomputable def ratFuncIntegersAlgEquiv :
    ringOfIntegers F (RatFunc F) ≃ₐ[F] Polynomial F :=
  { ratFuncIntegersEquiv F with
    commutes' := fun a => by
      change ratFuncIntegersEquiv F (algebraMap F (ringOfIntegers F (RatFunc F)) a) =
        algebraMap F (Polynomial F) a
      have h : algebraMap F (ringOfIntegers F (RatFunc F)) a =
          algebraMap F[X] (ringOfIntegers F (RatFunc F)) (Polynomial.C a) := rfl
      rw [h, ratFuncIntegersEquiv_algebraMap]
      rfl }

/-- 有理函数域的有限位置等价于 `F[X]` 的非零素理想。 -/
noncomputable def ratFuncFinitePlaceEquivPolynomialPrime :
    FinitePlace F (RatFunc F) ≃ HeightOneSpectrum (Polynomial F) :=
  HeightOneSpectrum.equivOfRingEquiv (ratFuncIntegersEquiv F)

/-- 多项式素理想的规范化生成元不可约。 -/
theorem irreducible_basePrimeMonicGenerator (P : HeightOneSpectrum (Polynomial F)) :
    Irreducible (basePrimeMonicGenerator F P.asIdeal P.ne_bot) := by
  have hprime : Prime (generator P.asIdeal) :=
    Ideal.prime_generator_of_prime P.prime
  have hirr : Irreducible (generator P.asIdeal) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mpr hprime
  exact (associated_normalize (generator P.asIdeal)).irreducible hirr

/-- 多项式素理想的规范化生成元首一且次数等于剩余域维数。 -/
theorem basePrimeMonicGenerator_monic_degree (P : HeightOneSpectrum (Polynomial F)) :
    (basePrimeMonicGenerator F P.asIdeal P.ne_bot).Monic ∧
      (basePrimeMonicGenerator F P.asIdeal P.ne_bot).natDegree =
        Module.finrank F (Polynomial F ⧸ P.asIdeal) := by
  haveI : P.asIdeal.IsMaximal := P.isMaximal
  refine ⟨basePrimeMonicGenerator_monic F P.asIdeal P.ne_bot, ?_⟩
  have hdeg : Module.finrank F (Polynomial F ⧸ P.asIdeal) = basePrimeDegree (F := F) P.asIdeal :=
    finrank_quotient_eq_basePrimeDegree (p := P.asIdeal)
  rw [basePrimeMonicGenerator_natDegree, ← hdeg]

/-- 有限位置到首一不可约多项式的映射。 -/
noncomputable def ratFuncPlacePolynomial (Q : FinitePlace F (RatFunc F)) : Polynomial F :=
  basePrimeMonicGenerator F (ratFuncFinitePlaceEquivPolynomialPrime F Q).asIdeal
    (ratFuncFinitePlaceEquivPolynomialPrime F Q).ne_bot

theorem ratFuncPlacePolynomial_monic (Q : FinitePlace F (RatFunc F)) :
    (ratFuncPlacePolynomial F Q).Monic :=
  basePrimeMonicGenerator_monic F _ _

theorem ratFuncPlacePolynomial_irreducible (Q : FinitePlace F (RatFunc F)) :
    Irreducible (ratFuncPlacePolynomial F Q) :=
  irreducible_basePrimeMonicGenerator F _

/-- 有理函数域的有限位置次数等于对应多项式次数。 -/
theorem placeDegree_eq_natDegree_ratFuncPlacePolynomial (Q : FinitePlace F (RatFunc F)) :
    placeDegree F (RatFunc F) Q = (ratFuncPlacePolynomial F Q).natDegree := by
  let P := ratFuncFinitePlaceEquivPolynomialPrime F Q
  have hmap : P.asIdeal = Q.asIdeal.map (ratFuncIntegersEquiv F) := by
    exact (Ideal.map_symm (f := (ratFuncIntegersEquiv F).symm) (I := Q.asIdeal)).symm
  have hquot : (ringOfIntegers F (RatFunc F) ⧸ Q.asIdeal) ≃ₐ[F]
      (Polynomial F ⧸ P.asIdeal) :=
    Ideal.quotientEquivAlg (I := Q.asIdeal) (J := P.asIdeal)
      (ratFuncIntegersAlgEquiv F) hmap
  rw [placeDegree, hquot.toLinearEquiv.finrank_eq]
  exact (basePrimeMonicGenerator_monic_degree F P).2.symm

/-- 同一素理想的规范化生成元相同。 -/
theorem normalize_generator_eq_of_ideal_eq {p q : Ideal (Polynomial F)}
    [p.IsPrincipal] [q.IsPrincipal] (hp : p ≠ ⊥) (hq : q ≠ ⊥) (h : p = q) :
    basePrimeMonicGenerator F p hp = basePrimeMonicGenerator F q hq := by
  cases h
  rfl

theorem ratFuncPlacePolynomial_eq_of_asIdeal_eq
    {g : Polynomial F} {Q : FinitePlace F (RatFunc F)} (hm : g.Monic) (hi : Irreducible g)
    (hQ : Q.asIdeal = Ideal.comap (ratFuncIntegersEquiv F) (Ideal.span {g})) :
    ratFuncPlacePolynomial F Q = g := by
  let P : HeightOneSpectrum (Polynomial F) :=
    ⟨Ideal.span {g}, by
      have hprime : Prime g := UniqueFactorizationMonoid.irreducible_iff_prime.mp hi
      exact Ideal.isPrime_span_singleton_of_prime hprime, by
        intro hbot
        exact hi.ne_zero (Ideal.span_singleton_eq_bot.mp hbot)⟩
  have hmap : Q.asIdeal.map (ratFuncIntegersEquiv F) = Ideal.span {g} := by
    rw [hQ]
    exact Ideal.map_comap_of_surjective _ (ratFuncIntegersEquiv F).surjective _
  have hPmap : (ratFuncFinitePlaceEquivPolynomialPrime F Q).asIdeal =
      Q.asIdeal.map (ratFuncIntegersEquiv F) := by
    change Q.asIdeal.comap (ratFuncIntegersEquiv F).symm.toRingHom = _
    exact (Ideal.map_symm (f := (ratFuncIntegersEquiv F).symm) (I := Q.asIdeal)).symm
  have hP : (ratFuncFinitePlaceEquivPolynomialPrime F Q).asIdeal = P.asIdeal :=
    hPmap.trans (hmap.trans rfl)
  have hmonic : basePrimeMonicGenerator F P.asIdeal P.ne_bot = g := by
    exact Polynomial.eq_of_monic_of_associated
      (basePrimeMonicGenerator_monic F P.asIdeal P.ne_bot) hm
      ((Ideal.span_singleton_eq_span_singleton.mp
        (span_basePrimeMonicGenerator F P.asIdeal P.ne_bot)).symm)
  change basePrimeMonicGenerator F
    (ratFuncFinitePlaceEquivPolynomialPrime F Q).asIdeal _ = g
  exact (normalize_generator_eq_of_ideal_eq F
    (ratFuncFinitePlaceEquivPolynomialPrime F Q).ne_bot P.ne_bot hP).trans hmonic

/-- 首一不可约多项式给出有理函数域的有限位置。 -/
noncomputable def finitePlaceOfMonicIrreducible (g : Polynomial F)
    (_hm : g.Monic) (hi : Irreducible g) : FinitePlace F (RatFunc F) :=
  finitePlaceOfIrreducible F g hi

theorem ratFuncPlacePolynomial_finitePlaceOfMonicIrreducible
    {g : Polynomial F} (hm : g.Monic) (hi : Irreducible g) :
    ratFuncPlacePolynomial F (finitePlaceOfMonicIrreducible F g hm hi) = g :=
  ratFuncPlacePolynomial_eq_of_asIdeal_eq F hm hi rfl

/-- 两个有限位置的规范化多项式相同则位置相同。 -/
theorem eq_of_ratFuncPlacePolynomial_eq {Q R : FinitePlace F (RatFunc F)}
    (h : ratFuncPlacePolynomial F Q = ratFuncPlacePolynomial F R) : Q = R := by
  let P_Q := ratFuncFinitePlaceEquivPolynomialPrime F Q
  let P_R := ratFuncFinitePlaceEquivPolynomialPrime F R
  apply ratFuncFinitePlaceEquivPolynomialPrime F |>.injective
  apply HeightOneSpectrum.ext
  calc
    P_Q.asIdeal = Ideal.span {ratFuncPlacePolynomial F Q} :=
      span_basePrimeMonicGenerator F P_Q.asIdeal P_Q.ne_bot
    _ = Ideal.span {ratFuncPlacePolynomial F R} := by rw [h]
    _ = P_R.asIdeal :=
      (span_basePrimeMonicGenerator F P_R.asIdeal P_R.ne_bot).symm

/-- 固定次数的 `P¹` 有限位置等价于该次数的首一不可约多项式。 -/
noncomputable def ratFuncPlacesOfDegreeEquivIrrMonic (n : ℕ) :
    placesOfDegree F (RatFunc F) n ≃ irrMonicFinsetQ (k := F) n := by
  classical
  let f : placesOfDegree F (RatFunc F) n → irrMonicFinsetQ (k := F) n := fun Q =>
    ⟨ratFuncPlacePolynomial F Q.1, by
      rw [mem_irrMonicFinsetQ]
      exact ⟨ratFuncPlacePolynomial_monic F Q.1,
        ratFuncPlacePolynomial_irreducible F Q.1, by
          rw [← placeDegree_eq_natDegree_ratFuncPlacePolynomial F Q.1]
          exact Q.2⟩⟩
  let g : irrMonicFinsetQ (k := F) n → placesOfDegree F (RatFunc F) n := fun P =>
    ⟨finitePlaceOfMonicIrreducible F P.1
        ((mem_irrMonicFinsetQ.mp P.2).1) ((mem_irrMonicFinsetQ.mp P.2).2.1), by
      change placeDegree F (RatFunc F)
        (finitePlaceOfMonicIrreducible F P.1 _ _) = n
      rw [placeDegree_eq_natDegree_ratFuncPlacePolynomial,
        ratFuncPlacePolynomial_finitePlaceOfMonicIrreducible]
      exact (mem_irrMonicFinsetQ.mp P.2).2.2⟩
  exact {
    toFun := f
    invFun := g
    left_inv := fun Q => by
      apply Subtype.ext
      apply eq_of_ratFuncPlacePolynomial_eq F
      exact ratFuncPlacePolynomial_finitePlaceOfMonicIrreducible F
        (ratFuncPlacePolynomial_monic F Q.1)
        (ratFuncPlacePolynomial_irreducible F Q.1)
    right_inv := fun P => by
      apply Subtype.ext
      exact ratFuncPlacePolynomial_finitePlaceOfMonicIrreducible F
        (mem_irrMonicFinsetQ.mp P.2).1 (mem_irrMonicFinsetQ.mp P.2).2.1
  }

theorem card_placesOfDegree_eq_irrMonic (n : ℕ) :
    Fintype.card (placesOfDegree F (RatFunc F) n) = (irrMonicFinsetQ (k := F) n).card := by
  rw [Fintype.card_congr (ratFuncPlacesOfDegreeEquivIrrMonic F n), Fintype.card_coe]

/-- `P¹` 的全位置数：`I_q(n)` 个有限位置，`n=1` 时另加无穷远点。 -/
theorem placeCount_ratFunc (n : ℕ) :
    placeCount F (RatFunc F) n =
      (irrMonicFinsetQ (k := F) n).card + if n = 1 then 1 else 0 := by
  rw [placeCount, card_placesOfDegree_eq_irrMonic, card_infinityZeroPlacesOfDegree]

/-- **`P¹` 的 Euler 对数导数系数**：`B_j = q^j + 1`（`j ≥ 1`）。 -/
theorem eulerB_ratFunc {j : ℕ} (hj : 1 ≤ j) :
    eulerB F (RatFunc F) j = (Fintype.card F : ℂ) ^ j + 1 := by
  classical
  have hfinite : (∑ d ∈ j.divisors, (d : ℂ) *
      ((irrMonicFinsetQ (k := F) d).card : ℂ)) = (Fintype.card F : ℂ) ^ j := by
    exact_mod_cast sum_divisors_irrMonic_card (k := F) hj
  unfold eulerB
  simp_rw [placeCount_ratFunc, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    mul_add]
  rw [Finset.sum_add_distrib, hfinite]
  have hone : 1 ∈ j.divisors := by
    rw [Nat.mem_divisors]
    exact ⟨one_dvd j, by omega⟩
  have hinf : (∑ d ∈ j.divisors, (d : ℂ) * (if d = 1 then (1 : ℂ) else 0)) = 1 := by
    rw [Finset.sum_eq_single 1]
    · simp
    · intro d _ hd1
      simp [hd1]
    · intro hnot
      exact (hnot hone).elim
  rw [hinf]

/-- **`P¹` 计数桥回归**：位置模型在第 `r` 层恰有 `q^r+1` 个代数点。 -/
theorem placeModelPointCount_ratFunc (p : ℕ) [Fact p.Prime] [CharP F p] [Finite F]
    {r : ℕ} [NeZero r] (hr : 1 ≤ r) :
    placeModelPointCount F (RatFunc F) (FiniteField.Extension F p r) r =
      (Fintype.card F ^ r + 1) := by
  letI : Fintype (FiniteField.Extension F p r) := Fintype.ofFinite _
  letI : DecidableEq (FiniteField.Extension F p r) := Classical.decEq _
  have hdiv : eulerB F (RatFunc F) r = (Fintype.card F : ℂ) ^ r + 1 :=
    eulerB_ratFunc F hr
  have hcast : (placeModelPointCount F (RatFunc F) (FiniteField.Extension F p r) r : ℂ) =
      ((Fintype.card F ^ r + 1 : ℕ) : ℂ) := by
    rw [← eulerB_eq_placeModelPointCount F (RatFunc F) (FiniteField.Extension F p r) hr
      (FiniteField.finrank_extension F p r)]
    rw [hdiv]
    push_cast
    ring
  exact_mod_cast hcast

/-- `P¹` 的有理 ζ 分子为空乘积，因此非极点处没有零点。 -/
theorem placeZetaFun_ratFunc_ne_zero (q u : ℂ)
    (hq : q = (Fintype.card F : ℂ)) (hu : u ≠ 1) (huq : q * u ≠ 1) :
    placeZetaFun (∅ : Multiset ℂ) q u ≠ 0 := by
  have hq' : q = (Fintype.card F : ℂ) := hq
  subst q
  unfold placeZetaFun
  simp only [Multiset.map_zero, Multiset.prod_zero, ne_eq]
  apply div_ne_zero one_ne_zero
  exact mul_ne_zero (sub_ne_zero.mpr hu.symm) (sub_ne_zero.mpr huq.symm)

/-- `P¹` 的 Euler 移位对数导数等于 `1/(1-u) + q/(1-qu)`。 -/
theorem placeLogDerivShift_ratFunc :
    placeLogDerivShift F (RatFunc F) =
      geomOne + PowerSeries.C (Fintype.card F : ℂ) * geomGeom (Fintype.card F : ℂ) := by
  ext n
  rw [placeLogDerivShift, PowerSeries.coeff_mk, map_add]
  simp only [PowerSeries.coeff_mk, eulerB_ratFunc F (Nat.succ_pos n),
    PowerSeries.coeff_C_mul, geomGeom, PowerSeries.coeff_mk]
  rw [pow_succ]
  ring

/-- **`P¹` 的位置 ζ 级数闭式**：`Z(u) = 1/((1-u)(1-qu))`。 -/
theorem placeZetaSer_ratFunc :
    placeZetaSer F (RatFunc F) = geomOne * geomGeom (Fintype.card F : ℂ) := by
  let H : PowerSeries ℂ := geomOne * geomGeom (Fintype.card F : ℂ)
  have hderiv : PowerSeries.derivative H
      = placeLogDerivShift F (RatFunc F) * H := by
    dsimp [H]
    rw [placeLogDerivShift_ratFunc]
    rw [Derivation.leibniz, deriv_geomOne, deriv_geomGeom]
    simp only [smul_eq_mul]
    ring
  apply eq_of_derivative_eq_mul (derivative_placeZetaSer F (RatFunc F)) hderiv
  rw [constantCoeff_placeZetaSer]
  dsimp only [H]
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mul]
  simp [geomOne, geomGeom]

/-! ## 一般特征值闭式接口在 `P¹` 上的实例化 -/

/-- 空特征值集时 Euler 分子为 `1`。 -/
theorem eulerNumerator_empty : eulerNumerator (∅ : Multiset ℂ) = 1 := by
  simp [eulerNumerator]

/-- **接口验证**：一般特征值闭式定理在 `K = F(X)` 上取空特征值集
（`P¹` 的 `H¹ = 0`）恰好恢复 `Z(u) = 1/((1-u)(1-qu))`。 -/
theorem placeZetaSer_ratFunc_via_eulerClosedForm :
    placeZetaSer F (RatFunc F) =
      eulerNumerator (∅ : Multiset ℂ) * geomOne * geomGeom (Fintype.card F : ℂ) :=
  placeZetaSer_eq_eulerClosedForm F (RatFunc F) (s := ∅) (h := fun r hr => by
    rw [eulerB_ratFunc F hr]
    simp)

end GeneralFunctionField
end FormalDerivativeRiemann
