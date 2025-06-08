import FormalDerivative.Algebra.FunctionFieldInfinityDegree
import FormalDerivative.Algebra.FunctionFieldNorm
import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.LinearAlgebra.Dimension.Domain

/-!
# 无穷远图的范数与除子次数

设 `K / F(X)` 是有限可分函数域，`y = X⁻¹`，`R = F[y]`，
`O∞ = R` 在 `K` 中的整闭包。本文件把有限图
（[FunctionFieldNorm.lean](FunctionFieldNorm.lean)）的范数–次数公式搬到无穷远图：

`infinityPrincipalDivisorDegree s = degY (intNorm_y s)`,  `s ∈ O∞ \ {0}`。

其中 `degY` 是 `R ≅ F[X]` 下 `F[X]` 的多项式次数。
-/

namespace FormalDerivative

open Polynomial FunctionField
open scoped Polynomial RatFunc nonZeroDivisors IntermediateField.algebraAdjoinAdjoin
open Submodule.IsPrincipal

noncomputable section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

/-! ## 基础实例 -/

instance infinityIntegers_finite : Module.Finite ↥(infinityPolynomials F K)
    (InfinityIntegers F K) := by
  haveI htow : IsScalarTower ↥(infinityPolynomials F K) ↥(infinityChartField F K) K :=
    infinityChart_tower F K
  exact @IsIntegralClosure.finite ↥(infinityPolynomials F K) ↥(infinityChartField F K)
    (inferInstance : CommRing ↥(infinityPolynomials F K))
    (inferInstance : Field ↥(infinityChartField F K))
    (inferInstance : Algebra ↥(infinityPolynomials F K) ↥(infinityChartField F K))
    (inferInstance : IsFractionRing ↥(infinityPolynomials F K) ↥(infinityChartField F K))
    K (inferInstance : Field K)
    (InfinityIntegers F K)
    (inferInstance : CommRing (InfinityIntegers F K))
    (inferInstance : Algebra ↥(infinityChartField F K) K)
    (inferInstance : Algebra ↥(infinityPolynomials F K) K)
    htow
    (inferInstance : Algebra (InfinityIntegers F K) K)
    (inferInstance : IsIntegralClosure (InfinityIntegers F K) ↥(infinityPolynomials F K) K)
    (inferInstance : Algebra ↥(infinityPolynomials F K) (InfinityIntegers F K))
    (inferInstance : IsScalarTower ↥(infinityPolynomials F K) (InfinityIntegers F K) K)
    (inferInstance : FiniteDimensional ↥(infinityChartField F K) K)
    (inferInstance : IsDomain ↥(infinityPolynomials F K))
    (inferInstance : Algebra.IsSeparable ↥(infinityChartField F K) K)
    (inferInstance : IsIntegrallyClosed ↥(infinityPolynomials F K))
    (inferInstance : IsNoetherianRing ↥(infinityPolynomials F K))

instance infinityChart_torsionFree : Module.IsTorsionFree ↥(infinityPolynomials F K) K := by
  haveI htow : IsScalarTower ↥(infinityPolynomials F K) ↥(infinityChartField F K) K :=
    infinityChart_tower F K
  exact @Module.IsTorsionFree.trans_faithfulSMul ↥(infinityPolynomials F K)
    ↥(infinityChartField F K) K
    (inferInstance : CommSemiring ↥(infinityPolynomials F K))
    (inferInstance : Semiring ↥(infinityChartField F K))
    (inferInstance : Algebra ↥(infinityPolynomials F K) ↥(infinityChartField F K))
    (inferInstance : FaithfulSMul ↥(infinityPolynomials F K) ↥(infinityChartField F K))
    (inferInstance : Nontrivial ↥(infinityPolynomials F K))
    (inferInstance : IsCancelMulZero ↥(infinityChartField F K))
    (inferInstance : AddCommMonoid K)
    (inferInstance : Module ↥(infinityChartField F K) K)
    (inferInstance : Module ↥(infinityPolynomials F K) K)
    (inferInstance : Module.IsTorsionFree ↥(infinityChartField F K) K) htow

instance infinityIntegers_torsionFree :
    Module.IsTorsionFree ↥(infinityPolynomials F K) (InfinityIntegers F K) :=
  Module.IsTorsionFree.of_faithfulSMul (S := ↥(infinityPolynomials F K))
    (R := InfinityIntegers F K) (A := K)

instance infinityIntegers_faithfulSMul :
    FaithfulSMul ↥(infinityPolynomials F K) (InfinityIntegers F K) := by
  rw [faithfulSMul_iff_algebraMap_injective]
  intro x y hxy
  exact Subtype.ext (by
    have h := congrArg (algebraMap (InfinityIntegers F K) K) hxy
    rwa [show algebraMap (InfinityIntegers F K) K
          (algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K) x)
        = algebraMap ↥(infinityPolynomials F K) K x from rfl,
      show algebraMap (InfinityIntegers F K) K
          (algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K) y)
        = algebraMap ↥(infinityPolynomials F K) K y from rfl] at h)

instance infinityIntegers_fractionRing_faithfulSMul :
    FaithfulSMul ↥(infinityPolynomials F K) (FractionRing (InfinityIntegers F K)) :=
  inferInstance

instance infinityIntegers_fractionRingAlgebra :
    Algebra (FractionRing ↥(infinityPolynomials F K)) (FractionRing (InfinityIntegers F K)) :=
  FractionRing.liftAlgebra _ _

instance infinityIntegers_fractionRing_separable :
    Algebra.IsSeparable (FractionRing ↥(infinityPolynomials F K))
      (FractionRing (InfinityIntegers F K)) := by
  refine Algebra.IsSeparable.of_equiv_equiv
    (FractionRing.algEquiv ↥(infinityPolynomials F K) ↥(infinityChartField F K)).symm.toRingEquiv
    (FractionRing.algEquiv (InfinityIntegers F K) K).symm.toRingEquiv ?_
  apply IsFractionRing.ringHom_ext (A := ↥(infinityPolynomials F K))
  intro x
  change algebraMap (FractionRing ↥(infinityPolynomials F K))
      (FractionRing (InfinityIntegers F K))
      ((FractionRing.algEquiv ↥(infinityPolynomials F K) ↥(infinityChartField F K)).symm
        (algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K) x)) =
    (FractionRing.algEquiv (InfinityIntegers F K) K).symm
      (algebraMap ↥(infinityChartField F K) K
        (algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K) x))
  rw [AlgEquiv.commutes]
  rw [FractionRing.algebraMap_liftAlgebra]
  rw [IsFractionRing.lift_algebraMap]
  rw [show algebraMap ↥(infinityChartField F K) K
        (algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K) x)
      = algebraMap ↥(infinityPolynomials F K) K x from rfl]
  rw [IsScalarTower.algebraMap_apply ↥(infinityPolynomials F K) (InfinityIntegers F K) K]
  rw [AlgEquiv.commutes ((FractionRing.algEquiv (InfinityIntegers F K) K).symm)
    (algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K) x)]
  rw [IsScalarTower.algebraMap_apply ↥(infinityPolynomials F K) (InfinityIntegers F K)
    (FractionRing (InfinityIntegers F K))]

/-! ## 无穷远图上的次数函数 `degY` -/

/-- 无穷远图表上的次数：经 `F[y] ≅ F[X]` 后的多项式次数。 -/
noncomputable def degY (z : ↥(infinityPolynomials F K)) : ℕ :=
  ((infinityPolynomialsAlgEquiv F K).symm z).natDegree

@[simp]
theorem degY_zero : degY F K 0 = 0 := by
  unfold degY
  simp

/-- `degY` 对乘法可加。 -/
theorem degY_mul {a b : ↥(infinityPolynomials F K)} (ha : a ≠ 0) (hb : b ≠ 0) :
    degY F K (a * b) = degY F K a + degY F K b := by
  unfold degY
  rw [map_mul]
  exact Polynomial.natDegree_mul
    (by simpa using (infinityPolynomialsAlgEquiv F K).symm.injective.ne ha)
    (by simpa using (infinityPolynomialsAlgEquiv F K).symm.injective.ne hb)

/-- `degY` 对幂可乘。 -/
theorem degY_pow (a : ↥(infinityPolynomials F K)) (n : ℕ) :
    degY F K (a ^ n) = n * degY F K a := by
  unfold degY
  rw [map_pow, Polynomial.natDegree_pow]

/-- `degY` 对有限乘积等于各项次数之和。 -/
theorem degY_prod {ι : Type*} (t : Finset ι)
    (f : ι → ↥(infinityPolynomials F K)) (hf : ∀ i ∈ t, f i ≠ 0) :
    degY F K (∏ i ∈ t, f i) = ∑ i ∈ t, degY F K (f i) := by
  unfold degY
  rw [map_prod]
  rw [Polynomial.natDegree_prod]
  intro i hi
  simpa using ((infinityPolynomialsAlgEquiv F K).symm.injective).ne (hf i hi)

/-- `degY` 在相伴元素上不变。 -/
theorem degY_associated {a b : ↥(infinityPolynomials F K)} (h : Associated a b) :
    degY F K a = degY F K b := by
  unfold degY
  apply Polynomial.natDegree_eq_of_degree_eq
  apply Polynomial.degree_eq_degree_of_associated
  obtain ⟨u, hu⟩ := h
  refine ⟨u.map (infinityPolynomialsAlgEquiv F K).symm, ?_⟩
  change (infinityPolynomialsAlgEquiv F K).symm a *
      (infinityPolynomialsAlgEquiv F K).symm (u : ↥(infinityPolynomials F K)) =
    (infinityPolynomialsAlgEquiv F K).symm b
  rw [← map_mul, hu]

/-! ## 无尽远图基曲线的素理想次数 -/

/-- 无穷远图基曲线的素理想次数：生成元的 `degY`。 -/
noncomputable def basePrimeDegreeY (p : Ideal ↥(infinityPolynomials F K)) [p.IsPrincipal] : ℕ :=
  degY F K (generator p)

/-- 无穷远图基曲线素理想的剩余域在 `F` 上的维数等于其次数。 -/
theorem finrank_quotient_eq_basePrimeDegreeY (p : Ideal ↥(infinityPolynomials F K))
    [p.IsPrincipal] [p.IsMaximal] :
    Module.finrank F (↥(infinityPolynomials F K) ⧸
        (p : Ideal ↥(infinityPolynomials F K))) = basePrimeDegreeY F K p := by
  classical
  set e := infinityPolynomialsAlgEquiv F K
  set p' : Ideal (Polynomial F) :=
    p.map (e.symm : ↥(infinityPolynomials F K) →+* Polynomial F)
  haveI hp'max : p'.IsMaximal :=
    Ideal.map_isMaximal_of_equiv (e.symm : ↥(infinityPolynomials F K) ≃+* Polynomial F)
      (p := p)
  have hq : Module.finrank F (↥(infinityPolynomials F K) ⧸ p) =
      Module.finrank F (Polynomial F ⧸ p') := by
    have hmap : Ideal.map (e.symm : ↥(infinityPolynomials F K) →+* Polynomial F) p = p' := rfl
    exact (Ideal.quotientEquivAlg (I := p) (J := p') e.symm hmap).toLinearEquiv.finrank_eq
  rw [hq, finrank_quotient_eq_basePrimeDegree]
  have hp'span : p' = Ideal.span {(e.symm (generator p) : Polynomial F)} := by
    show p.map (e.symm : ↥(infinityPolynomials F K) →+* Polynomial F) = _
    conv_lhs => rw [← Ideal.span_singleton_generator p]
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  have hgen : Associated (generator p') (e.symm (generator p)) := by
    rw [← Ideal.span_singleton_eq_span_singleton, Ideal.span_singleton_generator p', hp'span]
  rw [basePrimeDegree, basePrimeDegreeY]
  unfold degY
  exact Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_eq_degree_of_associated hgen)

/-! ## 剩余次数塔（无穷远图） -/

/-- 无穷远位置的剩余次数等于基曲线次数乘以惯性次数。 -/
theorem infinityDegree_eq_basePrimeDegreeY_mul_inertiaDeg (q : InfinityPlace F K) :
    infinityDegree F K q =
      basePrimeDegreeY F K (q.asIdeal.under ↥(infinityPolynomials F K)) *
        q.asIdeal.inertiaDeg ↥(infinityPolynomials F K) := by
  unfold infinityDegree
  haveI : (q.asIdeal.under ↥(infinityPolynomials F K)).IsMaximal :=
    Ideal.IsMaximal.of_isMaximal_liesOver
      (p := q.asIdeal.under ↥(infinityPolynomials F K)) (P := q.asIdeal)
  letI : Field (↥(infinityPolynomials F K) ⧸
      (q.asIdeal.under ↥(infinityPolynomials F K))) :=
    Ideal.Quotient.field (q.asIdeal.under ↥(infinityPolynomials F K))
  letI : Field (InfinityIntegers F K ⧸ q.asIdeal) := Ideal.Quotient.field q.asIdeal
  haveI : IsScalarTower F (↥(infinityPolynomials F K) ⧸
      (q.asIdeal.under ↥(infinityPolynomials F K))) (InfinityIntegers F K ⧸ q.asIdeal) :=
    .of_algebraMap_eq' rfl
  rw [Ideal.inertiaDeg_eq_of_isMaximal
    (p := q.asIdeal.under ↥(infinityPolynomials F K)) (q := q.asIdeal)]
  rw [← finrank_quotient_eq_basePrimeDegreeY
    (p := q.asIdeal.under ↥(infinityPolynomials F K))]
  exact (Module.IsTorsionFree.finrank_mul_finrank (R := F)
    (S := ↥(infinityPolynomials F K) ⧸ q.asIdeal.under ↥(infinityPolynomials F K))
    (M := InfinityIntegers F K ⧸ q.asIdeal)).symm

/-! ## 相对范数与主除子（无穷远图） -/

/-- 无穷远位置处，相对范数等于下方素理想的惯性次数次幂。 -/
theorem relNorm_prime_y (q : InfinityPlace F K) :
    Ideal.relNorm ↥(infinityPolynomials F K) q.asIdeal =
      (q.asIdeal.under ↥(infinityPolynomials F K)) ^
        q.asIdeal.inertiaDeg ↥(infinityPolynomials F K) :=
  Ideal.relNorm_eq_pow_of_isMaximal (P := q.asIdeal)
    (p := q.asIdeal.under ↥(infinityPolynomials F K))

/-- 无穷远主理想的相对范数按素因子分解。 -/
theorem relNorm_span_eq_finprod_y (s : InfinityIntegers F K) (hs : s ≠ 0) :
    Ideal.relNorm ↥(infinityPolynomials F K) (Ideal.span {s}) =
      ∏ᶠ q : InfinityPlace F K,
        (q.asIdeal.under ↥(infinityPolynomials F K)) ^
          (multiplicity q.asIdeal (Ideal.span {s}) *
            q.asIdeal.inertiaDeg ↥(infinityPolynomials F K)) := by
  classical
  have hI : Ideal.span {s} ≠ ⊥ := by
    rwa [Ne, Ideal.span_singleton_eq_bot]
  set g : InfinityPlace F K → Ideal (InfinityIntegers F K) :=
    fun q => q.asIdeal ^ multiplicity q.asIdeal (Ideal.span {s}) with hg
  have hgfin : (Function.mulSupport g).Finite := by
    have h := Ideal.hasFiniteMulSupport (R := InfinityIntegers F K) hI
    refine Set.Finite.subset h ?_
    intro q hq
    rw [Function.mem_mulSupport] at hq ⊢
    rwa [IsDedekindDomain.HeightOneSpectrum.maxPowDividing_eq_pow_multiplicity hI]
  conv_lhs => rw [← Ideal.finprod_heightOneSpectrum_pow_multiplicity hI]
  rw [finprod_eq_finsetProd_of_mulSupport_subset g (s := hgfin.toFinset) (by simp)]
  rw [map_prod]
  rw [finprod_eq_finsetProd_of_mulSupport_subset
    (fun q : InfinityPlace F K =>
      (q.asIdeal.under ↥(infinityPolynomials F K)) ^
        (multiplicity q.asIdeal (Ideal.span {s}) *
          q.asIdeal.inertiaDeg ↥(infinityPolynomials F K)))
    (s := hgfin.toFinset)]
  · refine Finset.prod_congr rfl ?_
    intro q _
    rw [hg]
    rw [map_pow, relNorm_prime_y, ← pow_mul, Nat.mul_comm]
  · intro q hq
    change q ∈ hgfin.toFinset
    rw [Set.Finite.mem_toFinset, Function.mem_mulSupport]
    intro hg1
    have hm : multiplicity q.asIdeal (Ideal.span {s}) = 0 := by
      have hpt : q.asIdeal ^ multiplicity q.asIdeal (Ideal.span {s}) = ⊤ := by
        simpa [hg, Ideal.one_eq_top] using hg1
      rcases Ideal.pow_eq_top_iff.mp hpt with h | h
      · exact absurd h q.isMaximal.ne_top
      · exact h
    exact hq (by simp [hm])

/-- 无穷远主理想范数的有限和分解。 -/
theorem span_intNorm_eq_prod_y (s : InfinityIntegers F K) (hs : s ≠ 0)
    (t : Finset (InfinityPlace F K))
    (ht : ∀ q, multiplicity q.asIdeal (Ideal.span {s}) ≠ 0 → q ∈ t) :
    Ideal.span {Algebra.intNorm ↥(infinityPolynomials F K) (InfinityIntegers F K) s} =
      ∏ q ∈ t, (Ideal.span {(generator (q.asIdeal.under ↥(infinityPolynomials F K)) :
          ↥(infinityPolynomials F K))}) ^
        (multiplicity q.asIdeal (Ideal.span {s}) *
          q.asIdeal.inertiaDeg ↥(infinityPolynomials F K)) := by
  classical
  rw [← Ideal.relNorm_singleton (R := ↥(infinityPolynomials F K))
    (S := InfinityIntegers F K) s]
  rw [relNorm_span_eq_finprod_y F K s hs]
  rw [finprod_eq_finsetProd_of_mulSupport_subset
    (fun q : InfinityPlace F K =>
      (q.asIdeal.under ↥(infinityPolynomials F K)) ^
        (multiplicity q.asIdeal (Ideal.span {s}) *
          q.asIdeal.inertiaDeg ↥(infinityPolynomials F K)))
    (s := t)]
  · refine Finset.prod_congr rfl ?_
    intro q _
    rw [Ideal.span_singleton_generator]
  · intro q hq
    change q ∈ t
    rw [Function.mem_mulSupport] at hq
    by_contra hqs
    apply hq
    have hm : multiplicity q.asIdeal (Ideal.span {s}) = 0 := by
      by_contra hne
      exact hqs (ht q hne)
    simp [hm]

/-- 无穷远整元素的范数次数等于各素因子贡献之和。 -/
theorem degY_intNorm_eq_sum (s : InfinityIntegers F K) (hs : s ≠ 0)
    (t : Finset (InfinityPlace F K))
    (ht : ∀ q, multiplicity q.asIdeal (Ideal.span {s}) ≠ 0 → q ∈ t) :
    degY F K (Algebra.intNorm ↥(infinityPolynomials F K) (InfinityIntegers F K) s) =
      ∑ q ∈ t, (multiplicity q.asIdeal (Ideal.span {s}) *
          q.asIdeal.inertiaDeg ↥(infinityPolynomials F K)) *
        basePrimeDegreeY F K (q.asIdeal.under ↥(infinityPolynomials F K)) := by
  classical
  set Z := Algebra.intNorm ↥(infinityPolynomials F K) (InfinityIntegers F K) s with hZ
  set g : InfinityPlace F K → ↥(infinityPolynomials F K) :=
    fun q => generator (q.asIdeal.under ↥(infinityPolynomials F K)) with hg
  set n : InfinityPlace F K → ℕ :=
    fun q => multiplicity q.asIdeal (Ideal.span {s}) *
      q.asIdeal.inertiaDeg ↥(infinityPolynomials F K) with hn
  have hspan : Ideal.span {Z} =
      ∏ q ∈ t, (Ideal.span {(g q : ↥(infinityPolynomials F K))}) ^ n q :=
    span_intNorm_eq_prod_y F K s hs t ht
  have hspan' : Ideal.span {Z} = Ideal.span {∏ q ∈ t, g q ^ n q} := by
    rw [hspan]
    simp_rw [Ideal.span_singleton_pow]
    rw [← Ideal.prod_span_singleton]
  have hg_ne : ∀ q ∈ t, g q ≠ 0 := by
    intro q _
    intro h0
    have hspan0 : Ideal.span {(g q : ↥(infinityPolynomials F K))} = ⊥ := by
      rw [h0]
      exact Ideal.span_singleton_eq_bot.mpr rfl
    have : (q.asIdeal.under ↥(infinityPolynomials F K)) = ⊥ := by
      rw [← Ideal.span_singleton_generator
        (q.asIdeal.under ↥(infinityPolynomials F K))]
      exact hspan0
    exact (Ideal.under_ne_bot (A := ↥(infinityPolynomials F K))
      (P := q.asIdeal) q.ne_bot) this
  have hassoc : Associated Z (∏ q ∈ t, g q ^ n q) :=
    Ideal.span_singleton_eq_span_singleton.mp hspan'
  calc degY F K Z = degY F K (∏ q ∈ t, g q ^ n q) := degY_associated F K hassoc
    _ = ∑ q ∈ t, degY F K (g q ^ n q) :=
      degY_prod F K t _ (fun q hq => pow_ne_zero _ (hg_ne q hq))
    _ = ∑ q ∈ t, (multiplicity q.asIdeal (Ideal.span {s}) *
          q.asIdeal.inertiaDeg ↥(infinityPolynomials F K)) *
        basePrimeDegreeY F K (q.asIdeal.under ↥(infinityPolynomials F K)) := by
      refine Finset.sum_congr rfl ?_
      intro q _
      rw [degY_pow, hn, hg, basePrimeDegreeY]

/-- 无穷远主除子次数公式：整元素的无穷远除子次数等于其范数的 `degY`。 -/
theorem infinityPrincipalDivisorDegree_eq_degY_intNorm (s : InfinityIntegers F K) (hs : s ≠ 0) :
    infinityPrincipalDivisorDegree F K (algebraMap (InfinityIntegers F K) K s) =
      (degY F K (Algebra.intNorm ↥(infinityPolynomials F K)
        (InfinityIntegers F K) s) : ℤ) := by
  classical
  have hI : Ideal.span {s} ≠ ⊥ := by
    rwa [Ne, Ideal.span_singleton_eq_bot]
  have hfin := Ideal.hasFiniteMulSupport (R := InfinityIntegers F K) hI
  have hfin' : (Function.mulSupport fun v : InfinityPlace F K =>
      v.maxPowDividing (Ideal.span {s})).Finite := hfin
  set t := hfin'.toFinset with htdef
  have ht : ∀ q, multiplicity q.asIdeal (Ideal.span {s}) ≠ 0 → q ∈ t := by
    intro q hq
    rw [htdef, Set.Finite.mem_toFinset, Function.mem_mulSupport]
    rw [IsDedekindDomain.HeightOneSpectrum.maxPowDividing_eq_pow_multiplicity hI,
      Ideal.one_eq_top]
    intro htop
    rcases Ideal.pow_eq_top_iff.mp htop with h | h
    · exact q.isMaximal.ne_top h
    · exact hq h
  have hdeg : infinityPrincipalDivisorDegree F K (algebraMap (InfinityIntegers F K) K s) =
      ∑ q ∈ t, (multiplicity q.asIdeal (Ideal.span {s}) : ℤ) * (infinityDegree F K q : ℤ) := by
    rw [infinityPrincipalDivisorDegree, infinityDivisorDegree]
    rw [Finsupp.sum_of_support_subset
      (infinityPrincipalDivisorFinsupp F K (algebraMap (InfinityIntegers F K) K s))
      (s := t) ?_ (fun P n => n * (infinityDegree F K P : ℤ)) (by intro i _; simp)]
    · refine Finset.sum_congr rfl ?_
      intro q _
      rw [infinityPrincipalDivisorFinsupp_apply,
        infinityPrincipalDivisor_algebraMap_eq_infinityOrder F K q hs,
        infinityOrder_algebraMap_eq_multiplicity F K q hs]
    · intro P hP
      by_contra hPs
      rw [Finsupp.mem_support_iff] at hP
      apply hP
      have hm0 : multiplicity P.asIdeal (Ideal.span {s}) = 0 := by
        by_contra hne
        exact hPs (ht P hne)
      rw [infinityPrincipalDivisorFinsupp_apply,
        infinityPrincipalDivisor_algebraMap_eq_infinityOrder F K P hs,
        infinityOrder_algebraMap_eq_multiplicity F K P hs, hm0]
      norm_num
  have hcast :
      (∑ q ∈ t, (multiplicity q.asIdeal (Ideal.span {s}) : ℤ) * (infinityDegree F K q : ℤ)) =
      ∑ q ∈ t,
        ((multiplicity q.asIdeal (Ideal.span {s}) *
          q.asIdeal.inertiaDeg ↥(infinityPolynomials F K) : ℕ) : ℤ) *
          (basePrimeDegreeY F K (q.asIdeal.under ↥(infinityPolynomials F K)) : ℤ) := by
    refine Finset.sum_congr rfl ?_
    intro q _
    rw [infinityDegree_eq_basePrimeDegreeY_mul_inertiaDeg]
    push_cast
    ring
  rw [hdeg, hcast, degY_intNorm_eq_sum F K s hs t ht]
  push_cast
  rfl

end

end FormalDerivative
