import FormalDerivative.Algebra.FunctionFieldComplete
import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.LinearAlgebra.Dimension.Domain
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# 范数与有限除子次数

设 `K / F(X)` 是有限可分函数域，`O_K` 是 `F[X]` 在 `K` 中的整闭包。
本文件证明有限图上的除子次数公式：

`principalDivisorDegree r = natDegree (intNorm r)`,  `r ∈ O_K \ {0}`。

证明路线：

* 位置剩余次数分解为基曲线次数与惯性次数之积（剩余域塔）；
* `Ideal.relNorm` 把 `O_K` 的素理想范回 `F[X]` 的素理想幂，指数为惯性次数；
* 主理想 `(r)` 的素因子分解经 `relNorm` 变成 `(intNorm r)` 的素因子分解；
* 对多项式次数按素因子次数求和。

这些结果与无穷远图的同类结果一起给出完整乘积公式。
-/

namespace FormalDerivative

open Polynomial FunctionField
open scoped Polynomial RatFunc nonZeroDivisors
open Submodule.IsPrincipal

noncomputable section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

/-! ## 基础实例

`relNorm` 的素理想取值需要 `Algebra.IsSeparable (FractionRing F[X]) (FractionRing O_K)`。
该可分性由假设 `Algebra.IsSeparable F⟮X⟯ K` 沿分式域同构搬运得到。 -/

/-- 函数域在 `F[X]` 上挠自由。 -/
local instance functionField_torsionFree : Module.IsTorsionFree (Polynomial F) K where
  isSMulRegular r hr m₁ m₂ hm := by
    have hinj : Function.Injective (algebraMap F[X] K) := FunctionField.algebraMap_injective F K
    have hr0 : algebraMap (Polynomial F) K r ≠ 0 := by
      simpa using hinj.ne hr.ne_zero
    have h : algebraMap (Polynomial F) K r * m₁ = algebraMap (Polynomial F) K r * m₂ := by
      simpa [Algebra.smul_def] using hm
    exact mul_left_cancel₀ hr0 h

/-- 整数环在 `F[X]` 上挠自由。 -/
local instance functionFieldIntegers_torsionFree :
    Module.IsTorsionFree (Polynomial F) (ringOfIntegers F K) :=
  Subalgebra.instIsTorsionFree (ringOfIntegers F K)

/-- `F[X] → O_K` 是忠实标量作用。 -/
local instance functionFieldIntegers_faithfulSMul :
    FaithfulSMul (Polynomial F) (ringOfIntegers F K) :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (FunctionField.ringOfIntegers.algebraMap_injective F K)

/-- `F[X] → FractionRing O_K` 是忠实标量作用。 -/
local instance functionFieldIntegers_fractionRing_faithfulSMul :
    FaithfulSMul (Polynomial F) (FractionRing (ringOfIntegers F K)) := inferInstance

/-- 分式域的代数结构。 -/
local instance functionFieldIntegers_fractionRingAlgebra :
    Algebra (FractionRing (Polynomial F)) (FractionRing (ringOfIntegers F K)) :=
  FractionRing.liftAlgebra _ _

/-- 可分性沿分式域同构搬运。 -/
local instance functionFieldIntegers_fractionRing_separable :
    Algebra.IsSeparable (FractionRing (Polynomial F)) (FractionRing (ringOfIntegers F K)) := by
  refine Algebra.IsSeparable.of_equiv_equiv
    (RatFunc.toFractionRingAlgEquiv (K := F) (Polynomial F)).toRingEquiv
    (FractionRing.algEquiv (ringOfIntegers F K) K).symm.toRingEquiv ?_
  apply IsFractionRing.ringHom_ext (A := Polynomial F)
  intro x
  change algebraMap (FractionRing F[X]) (FractionRing (ringOfIntegers F K))
      ((RatFunc.toFractionRingAlgEquiv (K := F) (Polynomial F)) (algebraMap F[X] F⟮X⟯ x)) =
    (FractionRing.algEquiv (ringOfIntegers F K) K).symm
      (algebraMap F⟮X⟯ K (algebraMap F[X] F⟮X⟯ x))
  rw [AlgEquiv.commutes (RatFunc.toFractionRingAlgEquiv (K := F) (Polynomial F)) x]
  rw [FractionRing.algebraMap_liftAlgebra]
  rw [IsFractionRing.lift_algebraMap]
  rw [← IsScalarTower.algebraMap_apply F[X] F⟮X⟯ K]
  rw [IsScalarTower.algebraMap_apply F[X] (ringOfIntegers F K) K]
  rw [AlgEquiv.commutes ((FractionRing.algEquiv (ringOfIntegers F K) K).symm)
    (algebraMap F[X] (ringOfIntegers F K) x)]
  rfl

/-! ## 基曲线素理想的次数 -/

/-- 基曲线素理想（极大理想）的次数：生成元的次数。 -/
noncomputable def basePrimeDegree (p : Ideal (Polynomial F)) [p.IsPrincipal] : ℕ :=
  (generator p).natDegree

/-- 基曲线素理想的剩余域在 `F` 上的维数等于其次数。 -/
theorem finrank_quotient_eq_basePrimeDegree (p : Ideal (Polynomial F)) [p.IsPrincipal]
    [p.IsMaximal] :
    Module.finrank F (Polynomial F ⧸ (p : Ideal (Polynomial F))) = basePrimeDegree (F := F) p := by
  rw [basePrimeDegree]
  conv_lhs => rw [← span_singleton_generator p]
  exact finrank_quotient_span_eq_natDegree

/-! ## 剩余次数塔 -/

/-- 位置剩余次数等于基曲线次数乘以惯性次数。 -/
theorem placeDegree_eq_basePrimeDegree_mul_inertiaDeg (q : FinitePlace F K) :
    placeDegree F K q =
      basePrimeDegree (F := F) (q.asIdeal.under (Polynomial F)) *
        q.asIdeal.inertiaDeg (Polynomial F) := by
  unfold placeDegree
  haveI : (q.asIdeal.under (Polynomial F)).IsMaximal :=
    Ideal.IsMaximal.of_isMaximal_liesOver (p := q.asIdeal.under (Polynomial F)) (P := q.asIdeal)
  letI : Field (Polynomial F ⧸ (q.asIdeal.under (Polynomial F))) :=
    Ideal.Quotient.field (q.asIdeal.under (Polynomial F))
  letI : Field (ringOfIntegers F K ⧸ q.asIdeal) := Ideal.Quotient.field q.asIdeal
  haveI : IsScalarTower F (Polynomial F ⧸ (q.asIdeal.under (Polynomial F)))
      (ringOfIntegers F K ⧸ q.asIdeal) := .of_algebraMap_eq' rfl
  rw [Ideal.inertiaDeg_eq_of_isMaximal (p := q.asIdeal.under (Polynomial F)) (q := q.asIdeal)]
  rw [← finrank_quotient_eq_basePrimeDegree (p := q.asIdeal.under (Polynomial F))]
  exact (Module.IsTorsionFree.finrank_mul_finrank (R := F)
    (S := Polynomial F ⧸ (q.asIdeal.under (Polynomial F)))
    (M := ringOfIntegers F K ⧸ q.asIdeal)).symm

/-! ## 相对范数在素位置上的取值 -/

/-- 有限位置处，相对范数等于下方素理想的惯性次数次幂。 -/
theorem relNorm_prime (q : FinitePlace F K) :
    Ideal.relNorm (Polynomial F) q.asIdeal =
      (q.asIdeal.under (Polynomial F)) ^ q.asIdeal.inertiaDeg (Polynomial F) :=
  Ideal.relNorm_eq_pow_of_isMaximal (P := q.asIdeal) (p := q.asIdeal.under (Polynomial F))

/-! ## 主理想的相对范数分解 -/

/-- 主理想 `(r)` 的相对范数按素因子分解：指数为阶乘以惯性次数。 -/
theorem relNorm_span_eq_finprod (r : ringOfIntegers F K) (hr : r ≠ 0) :
    Ideal.relNorm (Polynomial F) (Ideal.span {r}) =
      ∏ᶠ q : FinitePlace F K,
        (q.asIdeal.under (Polynomial F)) ^
          (multiplicity q.asIdeal (Ideal.span {r}) * q.asIdeal.inertiaDeg (Polynomial F)) := by
  classical
  have hI : Ideal.span {r} ≠ ⊥ := by
    rwa [Ne, Ideal.span_singleton_eq_bot]
  set g : FinitePlace F K → Ideal (ringOfIntegers F K) :=
    fun q => q.asIdeal ^ multiplicity q.asIdeal (Ideal.span {r}) with hg
  have hgfin : (Function.mulSupport g).Finite := by
    have h := Ideal.hasFiniteMulSupport (R := ringOfIntegers F K) hI
    refine Set.Finite.subset h ?_
    intro q hq
    rw [Function.mem_mulSupport] at hq ⊢
    rwa [IsDedekindDomain.HeightOneSpectrum.maxPowDividing_eq_pow_multiplicity hI]
  conv_lhs => rw [← Ideal.finprod_heightOneSpectrum_pow_multiplicity hI]
  rw [finprod_eq_finsetProd_of_mulSupport_subset g (s := hgfin.toFinset) (by simp)]
  rw [map_prod]
  rw [finprod_eq_finsetProd_of_mulSupport_subset
    (fun q : FinitePlace F K =>
      (q.asIdeal.under (Polynomial F)) ^
        (multiplicity q.asIdeal (Ideal.span {r}) * q.asIdeal.inertiaDeg (Polynomial F)))
    (s := hgfin.toFinset)]
  · refine Finset.prod_congr rfl ?_
    intro q _
    rw [hg]
    rw [map_pow, relNorm_prime, ← pow_mul, Nat.mul_comm]
  · intro q hq
    change q ∈ hgfin.toFinset
    rw [Set.Finite.mem_toFinset, Function.mem_mulSupport]
    intro hg1
    have hm : multiplicity q.asIdeal (Ideal.span {r}) = 0 := by
      have hpt : q.asIdeal ^ multiplicity q.asIdeal (Ideal.span {r}) = ⊤ := by
        simpa [hg, Ideal.one_eq_top] using hg1
      rcases Ideal.pow_eq_top_iff.mp hpt with h | h
      · exact absurd h q.isMaximal.ne_top
      · exact h
    exact hq (by simp [hm])

/-! ## 主理想的范数次数 -/

/-- 主理想 `(r)` 的范数在主理想意义下按素因子分解（有限和版本）。 -/
theorem span_intNorm_eq_prod (r : ringOfIntegers F K) (hr : r ≠ 0)
    (s : Finset (FinitePlace F K))
    (hs : ∀ q, multiplicity q.asIdeal (Ideal.span {r}) ≠ 0 → q ∈ s) :
    Ideal.span {Algebra.intNorm (Polynomial F) (ringOfIntegers F K) r} =
      ∏ q ∈ s, (Ideal.span {(generator (q.asIdeal.under (Polynomial F)) : Polynomial F)}) ^
        (multiplicity q.asIdeal (Ideal.span {r}) * q.asIdeal.inertiaDeg (Polynomial F)) := by
  classical
  rw [← Ideal.relNorm_singleton (R := Polynomial F) (S := ringOfIntegers F K) r]
  rw [relNorm_span_eq_finprod F K r hr]
  rw [finprod_eq_finsetProd_of_mulSupport_subset
    (fun q : FinitePlace F K =>
      (q.asIdeal.under (Polynomial F)) ^
        (multiplicity q.asIdeal (Ideal.span {r}) * q.asIdeal.inertiaDeg (Polynomial F)))
    (s := s)]
  · refine Finset.prod_congr rfl ?_
    intro q _
    rw [Ideal.span_singleton_generator]
  · intro q hq
    change q ∈ s
    rw [Function.mem_mulSupport] at hq
    by_contra hqs
    apply hq
    have hm : multiplicity q.asIdeal (Ideal.span {r}) = 0 := by
      by_contra hne
      exact hqs (hs q hne)
    simp [hm]

/-- 整元素的范数次数等于各素因子贡献之和。 -/
theorem natDegree_intNorm_eq_sum (r : ringOfIntegers F K) (hr : r ≠ 0)
    (s : Finset (FinitePlace F K))
    (hs : ∀ q, multiplicity q.asIdeal (Ideal.span {r}) ≠ 0 → q ∈ s) :
    (Algebra.intNorm (Polynomial F) (ringOfIntegers F K) r).natDegree =
      ∑ q ∈ s, (multiplicity q.asIdeal (Ideal.span {r}) * q.asIdeal.inertiaDeg (Polynomial F)) *
        basePrimeDegree (F := F) (q.asIdeal.under (Polynomial F)) := by
  classical
  set Z := Algebra.intNorm (Polynomial F) (ringOfIntegers F K) r with hZ
  set g : FinitePlace F K → Polynomial F :=
    fun q => generator (q.asIdeal.under (Polynomial F)) with hg
  set n : FinitePlace F K → ℕ :=
    fun q => multiplicity q.asIdeal (Ideal.span {r}) * q.asIdeal.inertiaDeg (Polynomial F) with hn
  have hspan : Ideal.span {Z} =
      ∏ q ∈ s, (Ideal.span {(g q : Polynomial F)}) ^ n q :=
    span_intNorm_eq_prod F K r hr s hs
  have hspan' : Ideal.span {Z} = Ideal.span {∏ q ∈ s, g q ^ n q} := by
    rw [hspan]
    simp_rw [Ideal.span_singleton_pow]
    rw [← Ideal.prod_span_singleton]
  have hg_ne : ∀ q ∈ s, g q ≠ 0 := by
    intro q _
    intro h0
    have hspan0 : Ideal.span {(g q : Polynomial F)} = ⊥ := by
      rw [h0]
      exact Ideal.span_singleton_eq_bot.mpr rfl
    have : (q.asIdeal.under (Polynomial F)) = ⊥ := by
      rw [← Ideal.span_singleton_generator (q.asIdeal.under (Polynomial F))]
      exact hspan0
    exact (Ideal.under_ne_bot (A := Polynomial F) (P := q.asIdeal) q.ne_bot) this
  have hne : (∏ q ∈ s, g q ^ n q) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro q hq
    exact pow_ne_zero _ (hg_ne q hq)
  have hassoc : Associated Z (∏ q ∈ s, g q ^ n q) :=
    Ideal.span_singleton_eq_span_singleton.mp hspan'
  have hdeg : Z.natDegree = (∏ q ∈ s, g q ^ n q).natDegree :=
    Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_eq_degree_of_associated hassoc)
  rw [hdeg, Polynomial.natDegree_prod _ _ (fun q hq => pow_ne_zero _ (hg_ne q hq))]
  refine Finset.sum_congr rfl ?_
  intro q _
  rw [Polynomial.natDegree_pow, hn, hg, basePrimeDegree]

/-- 有限主除子次数公式：整元素的除子次数等于其范数的次数。 -/
theorem principalDivisorDegree_eq_natDegree_intNorm (r : ringOfIntegers F K) (hr : r ≠ 0) :
    principalDivisorDegree F K (algebraMap (ringOfIntegers F K) K r) =
      ((Algebra.intNorm (Polynomial F) (ringOfIntegers F K) r).natDegree : ℤ) := by
  classical
  have hI : Ideal.span {r} ≠ ⊥ := by
    rwa [Ne, Ideal.span_singleton_eq_bot]
  have hfin := Ideal.hasFiniteMulSupport (R := ringOfIntegers F K) hI
  have hfin' : (Function.mulSupport fun v : FinitePlace F K =>
      v.maxPowDividing (Ideal.span {r})).Finite := hfin
  set s := hfin'.toFinset with hsdef
  have hs : ∀ q, multiplicity q.asIdeal (Ideal.span {r}) ≠ 0 → q ∈ s := by
    intro q hq
    rw [hsdef, Set.Finite.mem_toFinset, Function.mem_mulSupport]
    rw [IsDedekindDomain.HeightOneSpectrum.maxPowDividing_eq_pow_multiplicity hI,
      Ideal.one_eq_top]
    intro htop
    rcases Ideal.pow_eq_top_iff.mp htop with h | h
    · exact q.isMaximal.ne_top h
    · exact hq h
  have hdeg : principalDivisorDegree F K (algebraMap (ringOfIntegers F K) K r) =
      ∑ q ∈ s, (multiplicity q.asIdeal (Ideal.span {r}) : ℤ) * (placeDegree F K q : ℤ) := by
    rw [principalDivisorDegree, divisorDegree]
    rw [Finsupp.sum_of_support_subset
      (principalDivisorFinsupp F K (algebraMap (ringOfIntegers F K) K r))
      (s := s) ?_ (fun P n => n * (placeDegree F K P : ℤ)) (by intro i _; simp)]
    · refine Finset.sum_congr rfl ?_
      intro q _
      rw [principalDivisorFinsupp_apply, principalDivisor_algebraMap_eq_placeOrder F K q hr,
        placeOrder_algebraMap_eq_multiplicity F K q hr]
    · intro P hP
      by_contra hPs
      rw [Finsupp.mem_support_iff] at hP
      apply hP
      have hm0 : multiplicity P.asIdeal (Ideal.span {r}) = 0 := by
        by_contra hne
        exact hPs (hs P hne)
      rw [principalDivisorFinsupp_apply, principalDivisor_algebraMap_eq_placeOrder F K P hr,
        placeOrder_algebraMap_eq_multiplicity F K P hr, hm0]
      norm_num
  have hcast :
      (∑ q ∈ s, (multiplicity q.asIdeal (Ideal.span {r}) : ℤ) * (placeDegree F K q : ℤ)) =
      ∑ q ∈ s,
        ((multiplicity q.asIdeal (Ideal.span {r}) * q.asIdeal.inertiaDeg (Polynomial F) : ℕ) : ℤ) *
          (basePrimeDegree (F := F) (q.asIdeal.under (Polynomial F)) : ℤ) := by
    refine Finset.sum_congr rfl ?_
    intro q _
    rw [placeDegree_eq_basePrimeDegree_mul_inertiaDeg]
    push_cast
    ring
  rw [hdeg, hcast, natDegree_intNorm_eq_sum F K r hr s hs]
  push_cast
  rfl

/-! ## 基位置处的重数分拆 -/

/-- `X` 生成的基素理想的次数为 1。 -/
theorem basePrimeDegree_span_X :
    basePrimeDegree (F := F) (Ideal.span {(Polynomial.X : Polynomial F)}) = 1 := by
  classical
  have hgen : Associated (generator (Ideal.span {(Polynomial.X : Polynomial F)}))
      (Polynomial.X : Polynomial F) := by
    rw [← Ideal.span_singleton_eq_span_singleton]
    rw [Ideal.span_singleton_generator]
  rw [basePrimeDegree]
  rw [Polynomial.natDegree_eq_of_degree_eq
    (Polynomial.degree_eq_degree_of_associated hgen)]
  exact Polynomial.natDegree_X

/-- 基位置 `v0` 处的相对范数重数等于其上方各位置的阶乘惯性次数之和。 -/
theorem count_intNorm_eq_sum_fiber (r : ringOfIntegers F K) (hr : r ≠ 0)
    (s : Finset (FinitePlace F K))
    (hs : ∀ q, multiplicity q.asIdeal (Ideal.span {r}) ≠ 0 → q ∈ s)
    (v0 : IsDedekindDomain.HeightOneSpectrum (Polynomial F)) :
    FractionalIdeal.count (FractionRing (Polynomial F)) v0
        (Ideal.span {Algebra.intNorm (Polynomial F) (ringOfIntegers F K) r} :
          FractionalIdeal (nonZeroDivisors (Polynomial F)) (FractionRing (Polynomial F))) =
      ∑ q ∈ s, ((multiplicity q.asIdeal (Ideal.span {r}) *
          q.asIdeal.inertiaDeg (Polynomial F) : ℕ) : ℤ) *
        (if q.asIdeal.under (Polynomial F) = v0.asIdeal then 1 else 0) := by
  classical
  set g : FinitePlace F K → Polynomial F :=
    fun q => generator (q.asIdeal.under (Polynomial F)) with hg
  set n : FinitePlace F K → ℕ :=
    fun q => multiplicity q.asIdeal (Ideal.span {r}) * q.asIdeal.inertiaDeg (Polynomial F) with hn
  have hfac : Ideal.span {Algebra.intNorm (Polynomial F) (ringOfIntegers F K) r} =
      ∏ q ∈ s, (Ideal.span {(g q : Polynomial F)}) ^ n q :=
    span_intNorm_eq_prod F K r hr s hs
  have hcoe : (Ideal.span {Algebra.intNorm (Polynomial F) (ringOfIntegers F K) r} :
        FractionalIdeal (nonZeroDivisors (Polynomial F)) (FractionRing (Polynomial F))) =
      ∏ q ∈ s, (((Ideal.span {(g q : Polynomial F)}) ^ n q : Ideal (Polynomial F)) :
        FractionalIdeal (nonZeroDivisors (Polynomial F)) (FractionRing (Polynomial F))) := by
    calc (Ideal.span {Algebra.intNorm (Polynomial F) (ringOfIntegers F K) r} :
          FractionalIdeal (nonZeroDivisors (Polynomial F)) (FractionRing (Polynomial F)))
        = ((∏ q ∈ s, (Ideal.span {(g q : Polynomial F)}) ^ n q : Ideal (Polynomial F)) :
            FractionalIdeal (nonZeroDivisors (Polynomial F)) (FractionRing (Polynomial F))) := by
          rw [hfac]
      _ = ∏ q ∈ s, (((Ideal.span {(g q : Polynomial F)}) ^ n q : Ideal (Polynomial F)) :
            FractionalIdeal (nonZeroDivisors (Polynomial F)) (FractionRing (Polynomial F))) := by
          simpa only [FractionalIdeal.coeIdealHom_apply] using
            (map_prod (FractionalIdeal.coeIdealHom (nonZeroDivisors (Polynomial F))
              (FractionRing (Polynomial F)))
              (fun q => ((Ideal.span {(g q : Polynomial F)}) ^ n q : Ideal (Polynomial F))) s)
  rw [hcoe, FractionalIdeal.count_prod]
  · refine Finset.sum_congr rfl ?_
    intro q hq
    rw [FractionalIdeal.coeIdeal_pow, FractionalIdeal.count_pow, hn]
    have hq0 : Ideal.span {(g q : Polynomial F)} ≠ ⊥ := by
      rw [hg, Ideal.span_singleton_generator]
      exact Ideal.under_ne_bot (A := Polynomial F) (P := q.asIdeal) q.ne_bot
    have hqprime : (Ideal.span {(g q : Polynomial F)}).IsPrime := by
      rw [hg, Ideal.span_singleton_generator]
      exact (inferInstance : (q.asIdeal.under (Polynomial F)).IsMaximal).isPrime
    let vq : IsDedekindDomain.HeightOneSpectrum (Polynomial F) :=
      ⟨Ideal.span {(g q : Polynomial F)}, hqprime, hq0⟩
    have hcount : FractionalIdeal.count (FractionRing (Polynomial F)) v0
        ((Ideal.span {(g q : Polynomial F)}) :
          FractionalIdeal (nonZeroDivisors (Polynomial F)) (FractionRing (Polynomial F))) =
        if vq = v0 then 1 else 0 :=
      FractionalIdeal.count_maximal (FractionRing (Polynomial F)) v0 vq
    rw [hcount]
    have hvq_iff : vq = v0 ↔ q.asIdeal.under (Polynomial F) = v0.asIdeal := by
      rw [IsDedekindDomain.HeightOneSpectrum.ext_iff]
      show Ideal.span {(g q : Polynomial F)} = v0.asIdeal ↔
        q.asIdeal.under (Polynomial F) = v0.asIdeal
      rw [hg, Ideal.span_singleton_generator]
    rw [hvq_iff]
    rfl
  · intro q hq
    exact FractionalIdeal.coeIdeal_ne_zero.mpr (pow_ne_zero _ (by
      rw [hg, Ideal.span_singleton_generator]
      exact Ideal.under_ne_bot (A := Polynomial F) (P := q.asIdeal) q.ne_bot))

/-- 基位置 `(X)` 处范数的重数等于上方各位置阶乘惯性次数之和。 -/
theorem multiplicity_spanX_intNorm_eq_sum (r : ringOfIntegers F K) (hr : r ≠ 0)
    (s : Finset (FinitePlace F K))
    (hs : ∀ q, multiplicity q.asIdeal (Ideal.span {r}) ≠ 0 → q ∈ s) :
    (multiplicity (Ideal.span {(Polynomial.X : Polynomial F)})
        (Ideal.span {Algebra.intNorm (Polynomial F) (ringOfIntegers F K) r}) : ℤ) =
      ∑ q ∈ s, ((multiplicity q.asIdeal (Ideal.span {r}) *
          q.asIdeal.inertiaDeg (Polynomial F) : ℕ) : ℤ) *
        (if q.asIdeal.under (Polynomial F) = Ideal.span {(Polynomial.X : Polynomial F)}
          then 1 else 0) := by
  classical
  have hI : Ideal.span {r} ≠ ⊥ := by
    rwa [Ne, Ideal.span_singleton_eq_bot]
  let p0 : Ideal (Polynomial F) := Ideal.span {(Polynomial.X : Polynomial F)}
  have hp0max : p0.IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X
  have hp0ne : p0 ≠ ⊥ := by
    rw [show p0 = Ideal.span {(Polynomial.X : Polynomial F)} from rfl, Ne,
      Ideal.span_singleton_eq_bot]
    exact Polynomial.X_ne_zero
  let v0 : IsDedekindDomain.HeightOneSpectrum (Polynomial F) :=
    ⟨p0, hp0max.isPrime, hp0ne⟩
  have hN : Ideal.span {Algebra.intNorm (Polynomial F) (ringOfIntegers F K) r} ≠ ⊥ := by
    intro h
    rw [← Ideal.relNorm_singleton (R := Polynomial F) (S := ringOfIntegers F K) r] at h
    exact hI (Ideal.relNorm_eq_bot_iff.mp h)
  have hmult : FractionalIdeal.count (FractionRing (Polynomial F)) v0
      (Ideal.span {Algebra.intNorm (Polynomial F) (ringOfIntegers F K) r} :
        FractionalIdeal (nonZeroDivisors (Polynomial F)) (FractionRing (Polynomial F))) =
      (multiplicity (Ideal.span {(Polynomial.X : Polynomial F)})
        (Ideal.span {Algebra.intNorm (Polynomial F) (ringOfIntegers F K) r}) : ℤ) := by
    show FractionalIdeal.count (FractionRing (Polynomial F)) v0
      (Ideal.span {Algebra.intNorm (Polynomial F) (ringOfIntegers F K) r} :
        FractionalIdeal (nonZeroDivisors (Polynomial F)) (FractionRing (Polynomial F))) =
      (multiplicity p0
        (Ideal.span {Algebra.intNorm (Polynomial F) (ringOfIntegers F K) r}) : ℤ)
    rw [FractionalIdeal.count_coeIdeal _ _ hN,
      Ideal.count_associates_factors_eq hN hp0max.isPrime hp0ne]
    rw [Nat.cast_inj]
    have hfm : FiniteMultiplicity p0
        (Ideal.span {Algebra.intNorm (Polynomial F) (ringOfIntegers F K) r}) :=
      FiniteMultiplicity.of_prime_left v0.prime hN
    have h : (↑(Multiset.count p0
        (UniqueFactorizationMonoid.normalizedFactors
          (Ideal.span {Algebra.intNorm (Polynomial F) (ringOfIntegers F K) r}))) : ℕ∞) =
        ↑(multiplicity p0
          (Ideal.span {Algebra.intNorm (Polynomial F) (ringOfIntegers F K) r})) := by
      rw [show (↑(Multiset.count p0
          (UniqueFactorizationMonoid.normalizedFactors
            (Ideal.span {Algebra.intNorm (Polynomial F) (ringOfIntegers F K) r}))) : ℕ∞) =
          (UniqueFactorizationMonoid.normalizedFactors
            (Ideal.span {Algebra.intNorm (Polynomial F) (ringOfIntegers F K) r})).count
              (normalize p0) by rw [normalize_eq]]
      rw [← UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors
        v0.irreducible hN]
      exact FiniteMultiplicity.emultiplicity_eq_multiplicity hfm
    exact_mod_cast h
  rw [← hmult]
  exact count_intNorm_eq_sum_fiber F K r hr s hs v0

end

end FormalDerivative
