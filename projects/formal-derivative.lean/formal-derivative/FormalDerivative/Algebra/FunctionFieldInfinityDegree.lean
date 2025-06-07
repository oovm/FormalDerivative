import FormalDerivative.Algebra.FunctionFieldDegree

/-!
# 无穷远图的阶与分歧指数

本文件把无穷远位置处的阶 `infinityOrder` 与倒数图 `F[X⁻¹]` 上的分歧指数
`Ideal.ramificationIdx` 连接起来，并证明标准坐标 `X` 在无穷远处的
主除子次数等于 `-[K : F(X)]`。

为避免在展开 `infinityPolynomials = F[X⁻¹]` 时改写生成元引起依赖类型问题，
所有中间结论都对“图表坐标”`infinityCoord`（即 `y = X⁻¹` 在整数环中的像）
陈述，最后再与 `functionFieldX`、`functionFieldXInv` 互化。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors
open scoped IntermediateField.algebraAdjoinAdjoin
open Polynomial FunctionField

set_option maxHeartbeats 1000000

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

/-- 无穷远图的标准坐标：`y = X⁻¹` 作为 `F[y]` 的元素。 -/
noncomputable abbrev infinityChartX : ↥(infinityPolynomials F K) :=
  infinityPolynomialsAlgEquiv F K Polynomial.X

/-- `y = X⁻¹` 在 `F[y]` 中非零。 -/
theorem infinityChartX_ne_zero : infinityChartX F K ≠ 0 := by
  intro h
  have h2 : algebraMap ↥(infinityPolynomials F K) K (infinityChartX F K) = 0 := by
    rw [h, map_zero]
  rw [infinityChartX, infinityPolynomialsAlgEquiv,
    Polynomial.algEquivOfTranscendental_apply_X] at h2
  exact (inv_ne_zero (functionFieldX_ne_zero F K)) h2

/-- 标准坐标 `X⁻¹` 等于整数环中 `y` 的像。 -/
theorem functionFieldXInv_eq_algebraMap_X :
    functionFieldXInv F K =
      algebraMap (InfinityIntegers F K) K
        (algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K)
          (infinityChartX F K)) := by
  rw [infinityChartX, infinityPolynomialsAlgEquiv,
    Polynomial.algEquivOfTranscendental_apply_X]
  rfl

/-- 无穷远图的标准坐标 `y` 在 `K` 中的像。 -/
noncomputable def infinityCoord : K :=
  algebraMap (InfinityIntegers F K) K
    (algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K)
      (infinityChartX F K))

/-- `infinityCoord` 就是 `X⁻¹`。 -/
theorem infinityCoord_eq : infinityCoord F K = functionFieldXInv F K :=
  (functionFieldXInv_eq_algebraMap_X F K).symm

/-- `y` 在整数环中的像非零。 -/
theorem algebraMap_infinityChartX_ne_zero :
    algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K)
      (infinityChartX F K) ≠ 0 := by
  intro h
  have h2 : infinityCoord F K = 0 := by
    rw [infinityCoord, h, map_zero]
  rw [infinityCoord_eq] at h2
  exact (inv_ne_zero (functionFieldX_ne_zero F K)) h2

/-- 无穷远位置处 `y` 的阶等于重数。 -/
theorem infinityOrder_algebraMap_eq_multiplicity (P : InfinityPlace F K)
    {r : InfinityIntegers F K} (hr : r ≠ 0) :
    infinityOrder F K P (algebraMap (InfinityIntegers F K) K r) =
      (multiplicity P.asIdeal (Ideal.span {r}) : ℤ) := by
  rw [infinityOrder, P.valuation_of_algebraMap r,
    P.intValuation_eq_exp_neg_multiplicity hr]
  simp

/-- 无穷远位置处 `y` 的阶等于分歧指数。 -/
theorem infinityOrder_infinityCoord_eq_ramificationIdx (P : InfinityPlace F K)
    (hP : P.asIdeal ∈
      (Ideal.span {infinityChartX F K}).primesOver (InfinityIntegers F K)) :
    infinityOrder F K P (infinityCoord F K) =
      (P.asIdeal.ramificationIdx ↥(infinityPolynomials F K) : ℤ) := by
  unfold infinityCoord
  have hX := algebraMap_infinityChartX_ne_zero F K
  rw [infinityOrder_algebraMap_eq_multiplicity F K P hX]
  congr 1
  have hlies : P.asIdeal.LiesOver (Ideal.span {infinityChartX F K}) := hP.2
  haveI : P.asIdeal.LiesOver (Ideal.span {infinityChartX F K}) := hlies
  have hmap : (Ideal.span {infinityChartX F K}).map
      (algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K)) ≠ ⊥ := by
    rw [Ideal.map_span, Set.image_singleton]
    intro hbot
    exact hX (Ideal.span_singleton_eq_bot.mp hbot)
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity
    (p := Ideal.span {infinityChartX F K}) (q := P.asIdeal) hmap]
  rw [Ideal.map_span, Set.image_singleton]

/-- 无穷远整数环元素的主理想重数与无穷远阶一致。 -/
theorem infinityPrincipalDivisor_algebraMap_eq_infinityOrder (P : InfinityPlace F K)
    {r : InfinityIntegers F K} (hr : r ≠ 0) :
    infinityPrincipalDivisor F K (algebraMap (InfinityIntegers F K) K r) P =
      infinityOrder F K P (algebraMap (InfinityIntegers F K) K r) := by
  rw [infinityPrincipalDivisor_apply, infinityOrder_algebraMap_eq_multiplicity F K P hr]
  have hrK : algebraMap (InfinityIntegers F K) K r ≠ 0 :=
    (IsFractionRing.injective (InfinityIntegers F K) K).ne hr
  have hspan : FractionalIdeal.spanSingleton (nonZeroDivisors (InfinityIntegers F K))
      (algebraMap (InfinityIntegers F K) K r) ≠ 0 := by
    rwa [Ne, FractionalIdeal.spanSingleton_eq_zero_iff]
  have h_aJ : FractionalIdeal.spanSingleton (nonZeroDivisors (InfinityIntegers F K))
      (algebraMap (InfinityIntegers F K) K r) =
      FractionalIdeal.spanSingleton (nonZeroDivisors (InfinityIntegers F K))
          ((algebraMap (InfinityIntegers F K) K) (1 : InfinityIntegers F K))⁻¹ *
        ↑(Ideal.span {r}) := by
    rw [map_one, inv_one, FractionalIdeal.spanSingleton_one, one_mul,
      FractionalIdeal.coeIdeal_span_singleton]
  rw [FractionalIdeal.count_well_defined (K := K) P hspan h_aJ]
  have hJ : Ideal.span {r} ≠ 0 := by
    simpa [Ideal.span_singleton_eq_bot] using hr
  rw [show (Associates.mk P.asIdeal).count
        (Associates.mk (Ideal.span {r})).factors =
      FractionalIdeal.count K P (↑(Ideal.span {r}) : FractionalIdeal
        (nonZeroDivisors (InfinityIntegers F K)) K) from
    (FractionalIdeal.count_coeIdeal K P hJ).symm]
  rw [show (Associates.mk P.asIdeal).count
        (Associates.mk (Ideal.span {(1 : InfinityIntegers F K)})).factors = 0 from by
    rw [Ideal.span_singleton_one, ← Ideal.one_eq_top, Associates.mk_one,
      Associates.factors_one, Associates.count_zero P.associates_irreducible]]
  rw [Nat.cast_zero, sub_zero]
  rw [FractionalIdeal.count_coeIdeal K P hJ]
  have hfm : FiniteMultiplicity P.asIdeal (Ideal.span {r}) :=
    FiniteMultiplicity.of_prime_left P.prime hJ
  rw [Ideal.count_associates_factors_eq hJ P.isPrime P.ne_bot]
  rw [Nat.cast_inj]
  have h : (↑(Multiset.count P.asIdeal
      (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {r}))) : ℕ∞) =
      ↑(multiplicity P.asIdeal (Ideal.span {r})) := by
    rw [show (↑(Multiset.count P.asIdeal
        (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {r}))) : ℕ∞) =
        (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {r})).count
          (normalize P.asIdeal) by rw [normalize_eq]]
    rw [← UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors
      P.irreducible hJ]
    exact FiniteMultiplicity.emultiplicity_eq_multiplicity hfm
  exact_mod_cast h

/-- 主除子在无穷远图表坐标 `y` 处的值与无穷远阶一致。 -/
theorem infinityPrincipalDivisor_infinityCoord_eq (P : InfinityPlace F K) :
    infinityPrincipalDivisor F K (infinityCoord F K) P =
      infinityOrder F K P (infinityCoord F K) := by
  unfold infinityCoord
  exact infinityPrincipalDivisor_algebraMap_eq_infinityOrder F K P
    (algebraMap_infinityChartX_ne_zero F K)

/-- 不在 `(y)` 之上的无穷远位置处，`y` 的阶为零。 -/
theorem infinityOrder_infinityCoord_eq_zero_of_not_mem (P : InfinityPlace F K)
    (hP : P.asIdeal ∉
      (Ideal.span {infinityChartX F K}).primesOver (InfinityIntegers F K)) :
    infinityOrder F K P (infinityCoord F K) = 0 := by
  unfold infinityCoord
  have hX := algebraMap_infinityChartX_ne_zero F K
  rw [infinityOrder_algebraMap_eq_multiplicity F K P hX]
  have hnot : ¬ P.asIdeal ∣ Ideal.span
      {algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K)
        (infinityChartX F K)} := by
    intro hdvd
    apply hP
    have hpMax : (Ideal.span {infinityChartX F K}).IsMaximal := by
      haveI : (Ideal.span {(Polynomial.X : Polynomial F)}).IsMaximal :=
        PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X
      have hmap : Ideal.map (infinityPolynomialsAlgEquiv F K).toRingHom
          (Ideal.span {(Polynomial.X : Polynomial F)}) =
            Ideal.span {infinityChartX F K} := by
        rw [Ideal.map_span, Set.image_singleton]
        rfl
      rw [← hmap]
      exact Ideal.map_isMaximal_of_equiv (infinityPolynomialsAlgEquiv F K)
    haveI : (Ideal.span {infinityChartX F K}).IsMaximal := hpMax
    refine ⟨P.isPrime, ?_⟩
    rw [Ideal.liesOver_iff_dvd_map P.isPrime.ne_top]
    rwa [Ideal.map_span, Set.image_singleton]
  rw [multiplicity_eq_zero_of_not_dvd hnot, Nat.cast_zero]

/-- 无穷远位置处 `y` 的阶等于分歧指数（用 `infinityOrder` 表达）。 -/
theorem infinityOrder_functionFieldXInv_eq_ramificationIdx (P : InfinityPlace F K)
    (hP : P.asIdeal ∈
      (Ideal.span {infinityChartX F K}).primesOver (InfinityIntegers F K)) :
    infinityOrder F K P (functionFieldXInv F K) =
      (P.asIdeal.ramificationIdx ↥(infinityPolynomials F K) : ℤ) := by
  conv_lhs => rw [← infinityCoord_eq]
  exact infinityOrder_infinityCoord_eq_ramificationIdx F K P hP

/-- 多项式商在 `0` 处的取值。 -/
theorem quotientSpanXAlgEquiv_mk (p : Polynomial F) :
    quotientSpanXAlgEquiv F (Ideal.Quotient.mk _ p) = Polynomial.eval 0 p := by
  rw [quotientSpanXAlgEquiv, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk,
    Polynomial.quotientSpanXSubCAlgEquiv_mk]

/-- `F[y] ⧸ (y) ≅ F`：在 `y = 0` 处求值。 -/
noncomputable def quotientSpanInfinityXAlgEquiv :
    (↥(infinityPolynomials F K) ⧸ Ideal.span {infinityChartX F K}) ≃ₐ[F] F :=
  (Ideal.quotientEquivAlg (I := Ideal.span {infinityChartX F K})
    (J := Ideal.span {(Polynomial.X : Polynomial F)})
    (infinityPolynomialsAlgEquiv F K).symm
    (by
      rw [Ideal.map_span, Set.image_singleton]
      simp [infinityChartX])).trans
  (quotientSpanXAlgEquiv F)

/-- 无穷远商等价的显式取值。 -/
theorem quotientSpanInfinityXAlgEquiv_mk (r : ↥(infinityPolynomials F K)) :
    quotientSpanInfinityXAlgEquiv F K (Ideal.Quotient.mk _ r) =
      Polynomial.eval 0 ((infinityPolynomialsAlgEquiv F K).symm r) := by
  rw [quotientSpanInfinityXAlgEquiv, AlgEquiv.trans_apply, Ideal.quotientEquivAlg_mk,
    quotientSpanXAlgEquiv_mk]

/-- 无穷远位置的剩余次数等于惯性次数。 -/
theorem infinityDegree_eq_inertiaDeg (P : InfinityPlace F K)
    (hP : P.asIdeal ∈
      (Ideal.span {infinityChartX F K}).primesOver (InfinityIntegers F K)) :
    infinityDegree F K P =
      Ideal.inertiaDeg P.asIdeal ↥(infinityPolynomials F K) := by
  have hpMax : (Ideal.span {infinityChartX F K}).IsMaximal := by
    haveI : (Ideal.span {(Polynomial.X : Polynomial F)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X
    have hmap : Ideal.map (infinityPolynomialsAlgEquiv F K).toRingHom
        (Ideal.span {(Polynomial.X : Polynomial F)}) =
          Ideal.span {infinityChartX F K} := by
      rw [Ideal.map_span, Set.image_singleton]
      rfl
    rw [← hmap]
    exact Ideal.map_isMaximal_of_equiv (infinityPolynomialsAlgEquiv F K)
  haveI : (Ideal.span {infinityChartX F K}).IsMaximal := hpMax
  have hqMax : P.asIdeal.IsMaximal := Ideal.isMaximal_of_mem_primesOver hP
  haveI : P.asIdeal.IsMaximal := hqMax
  haveI hlies : P.asIdeal.LiesOver (Ideal.span {infinityChartX F K}) := hP.2
  rw [Ideal.inertiaDeg_eq_of_isMaximal
    (p := Ideal.span {infinityChartX F K}) (q := P.asIdeal)]
  unfold infinityDegree
  symm
  refine Algebra.finrank_eq_of_equiv_equiv (quotientSpanInfinityXAlgEquiv F K).toRingEquiv
    (RingEquiv.refl _) ?_
  haveI hTowerF : IsScalarTower F ↥(infinityPolynomials F K) (InfinityIntegers F K) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hcomp : (algebraMap (↥(infinityPolynomials F K) ⧸ Ideal.span {infinityChartX F K})
        (InfinityIntegers F K ⧸ P.asIdeal)).comp
      (algebraMap F (↥(infinityPolynomials F K) ⧸ Ideal.span {infinityChartX F K})) =
      algebraMap F (InfinityIntegers F K ⧸ P.asIdeal) := by
    ext a
    change Ideal.Quotient.mk P.asIdeal
        (algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K)
          (algebraMap F ↥(infinityPolynomials F K) a)) =
      Ideal.Quotient.mk P.asIdeal (algebraMap F (InfinityIntegers F K) a)
    rw [← IsScalarTower.algebraMap_apply F ↥(infinityPolynomials F K) (InfinityIntegers F K)]
  apply RingHom.ext
  intro x
  have hx : x = algebraMap F (↥(infinityPolynomials F K) ⧸
      Ideal.span {infinityChartX F K}) ((quotientSpanInfinityXAlgEquiv F K) x) := by
    conv_lhs => rw [← (quotientSpanInfinityXAlgEquiv F K).symm_apply_apply x]
    exact (quotientSpanInfinityXAlgEquiv F K).symm.commutes
      (quotientSpanInfinityXAlgEquiv F K x)
  have hL : (quotientSpanInfinityXAlgEquiv F K)
      (algebraMap F (↥(infinityPolynomials F K) ⧸ Ideal.span {infinityChartX F K})
        ((quotientSpanInfinityXAlgEquiv F K) x)) = (quotientSpanInfinityXAlgEquiv F K) x :=
    (quotientSpanInfinityXAlgEquiv F K).commutes _
  rw [hx]
  change algebraMap F (InfinityIntegers F K ⧸ P.asIdeal)
      ((quotientSpanInfinityXAlgEquiv F K)
        (algebraMap F (↥(infinityPolynomials F K) ⧸ Ideal.span {infinityChartX F K})
          ((quotientSpanInfinityXAlgEquiv F K) x))) =
    algebraMap (↥(infinityPolynomials F K) ⧸ Ideal.span {infinityChartX F K})
      (InfinityIntegers F K ⧸ P.asIdeal)
      (algebraMap F (↥(infinityPolynomials F K) ⧸ Ideal.span {infinityChartX F K})
        ((quotientSpanInfinityXAlgEquiv F K) x))
  rw [hL]
  exact (RingHom.congr_fun hcomp ((quotientSpanInfinityXAlgEquiv F K) x)).symm

/-- 无穷远图表坐标 `y` 的主除子次数等于函数域次数。 -/
theorem infinityPrincipalDivisorDegree_infinityCoord :
    infinityPrincipalDivisorDegree F K (infinityCoord F K) =
      (Module.finrank ↥(infinityChartField F K) K : ℤ) := by
  classical
  set p : Ideal ↥(infinityPolynomials F K) :=
    Ideal.span {infinityChartX F K} with hp_def
  have hp0 : p ≠ 0 := by
    rw [hp_def]
    intro h
    exact infinityChartX_ne_zero F K (Ideal.span_singleton_eq_bot.mp h)
  have hpMax : p.IsMaximal := by
    rw [hp_def]
    haveI : (Ideal.span {(Polynomial.X : Polynomial F)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X
    have hmap : Ideal.map (infinityPolynomialsAlgEquiv F K).toRingHom
        (Ideal.span {(Polynomial.X : Polynomial F)}) =
          Ideal.span {infinityChartX F K} := by
      rw [Ideal.map_span, Set.image_singleton]
      rfl
    rw [← hmap]
    exact Ideal.map_isMaximal_of_equiv (infinityPolynomialsAlgEquiv F K)
  haveI : p.IsMaximal := hpMax
  haveI hTorsion : Module.IsTorsionFree ↥(infinityPolynomials F K) (InfinityIntegers F K) :=
    { isSMulRegular := fun {r} hr m₁ m₂ hm => by
        have hr0 : r ≠ 0 := isRegular_iff_ne_zero.mp hr
        have hmap0 : algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K) r ≠ 0 := by
          intro h
          apply hr0
          apply Subtype.ext
          exact congrArg (fun x : InfinityIntegers F K => (x : K)) h
        change algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K) r * m₁ =
          algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K) r * m₂ at hm
        exact mul_left_cancel₀ hmap0 hm }
  haveI hTorsionK : Module.IsTorsionFree ↥(infinityPolynomials F K) K :=
    { isSMulRegular := fun {r} hr m₁ m₂ hm => by
        have hr0 : r ≠ 0 := isRegular_iff_ne_zero.mp hr
        have hmap0 : algebraMap ↥(infinityPolynomials F K) K r ≠ 0 := by
          intro h
          apply hr0
          apply Subtype.ext
          exact h
        change algebraMap ↥(infinityPolynomials F K) K r * m₁ =
          algebraMap ↥(infinityPolynomials F K) K r * m₂ at hm
        exact mul_left_cancel₀ hmap0 hm }
  haveI hFinite : Module.Finite ↥(infinityPolynomials F K) (InfinityIntegers F K) :=
    @IsIntegralClosure.finite
      ↥(infinityPolynomials F K) ↥(infinityChartField F K)
      (inferInstance : CommRing ↥(infinityPolynomials F K))
      (inferInstance : Field ↥(infinityChartField F K))
      (inferInstance : Algebra ↥(infinityPolynomials F K) ↥(infinityChartField F K))
      (inferInstance : IsFractionRing ↥(infinityPolynomials F K) ↥(infinityChartField F K))
      K (inferInstance : Field K)
      (InfinityIntegers F K)
      (inferInstance : CommRing (InfinityIntegers F K))
      (inferInstance : Algebra ↥(infinityChartField F K) K)
      (inferInstance : Algebra ↥(infinityPolynomials F K) K)
      (infinityChart_tower F K)
      (inferInstance : Algebra (InfinityIntegers F K) K)
      (inferInstance : IsIntegralClosure (InfinityIntegers F K) ↥(infinityPolynomials F K) K)
      (inferInstance : Algebra ↥(infinityPolynomials F K) (InfinityIntegers F K))
      (inferInstance : IsScalarTower ↥(infinityPolynomials F K) (InfinityIntegers F K) K)
      (inferInstance : FiniteDimensional ↥(infinityChartField F K) K)
      (inferInstance : IsDomain ↥(infinityPolynomials F K))
      (inferInstance : Algebra.IsSeparable ↥(infinityChartField F K) K)
      (inferInstance : IsIntegrallyClosed ↥(infinityPolynomials F K))
      (inferInstance : IsNoetherianRing ↥(infinityPolynomials F K))
  haveI hFree : Module.Free ↥(infinityPolynomials F K) (InfinityIntegers F K) :=
    @IsIntegralClosure.module_free
      ↥(infinityPolynomials F K) ↥(infinityChartField F K)
      (inferInstance : CommRing ↥(infinityPolynomials F K))
      (inferInstance : Field ↥(infinityChartField F K))
      (inferInstance : Algebra ↥(infinityPolynomials F K) ↥(infinityChartField F K))
      (inferInstance : IsFractionRing ↥(infinityPolynomials F K) ↥(infinityChartField F K))
      K (inferInstance : Field K)
      (InfinityIntegers F K)
      (inferInstance : CommRing (InfinityIntegers F K))
      (inferInstance : Algebra ↥(infinityChartField F K) K)
      (inferInstance : Algebra ↥(infinityPolynomials F K) K)
      (infinityChart_tower F K)
      (inferInstance : Algebra (InfinityIntegers F K) K)
      (inferInstance : IsIntegralClosure (InfinityIntegers F K) ↥(infinityPolynomials F K) K)
      (inferInstance : Algebra ↥(infinityPolynomials F K) (InfinityIntegers F K))
      (inferInstance : IsScalarTower ↥(infinityPolynomials F K) (InfinityIntegers F K) K)
      (inferInstance : FiniteDimensional ↥(infinityChartField F K) K)
      (inferInstance : IsDomain ↥(infinityPolynomials F K))
      (inferInstance : Algebra.IsSeparable ↥(infinityChartField F K) K)
      hTorsionK
      (inferInstance : IsPrincipalIdealRing ↥(infinityPolynomials F K))
  let e := IsDedekindDomain.HeightOneSpectrum.equivPrimesOver
    (A := ↥(infinityPolynomials F K)) (p := p) (B := InfinityIntegers F K) hp0
  letI : Fintype {v : InfinityPlace F K //
      v.asIdeal ∣ p.map (algebraMap ↥(infinityPolynomials F K)
        (InfinityIntegers F K))} :=
    Fintype.ofEquiv _ e.symm
  set t : Finset (InfinityPlace F K) :=
    Finset.univ.image
      (fun v : {v : InfinityPlace F K //
        v.asIdeal ∣ p.map (algebraMap ↥(infinityPolynomials F K)
          (InfinityIntegers F K))} => v.1)
    with ht_def
  have hmem_of_mem_t : ∀ P ∈ t,
      P.asIdeal ∈ p.primesOver (InfinityIntegers F K) := by
    intro P hP
    rw [ht_def, Finset.mem_image] at hP
    obtain ⟨v, -, rfl⟩ := hP
    exact ⟨v.1.isPrime,
      (Ideal.liesOver_iff_dvd_map (p := p) (P := v.1.asIdeal) v.1.isPrime.ne_top).mpr v.2⟩
  have hsupport : (infinityPrincipalDivisorFinsupp F K (infinityCoord F K)).support ⊆ t := by
    intro P hP
    by_contra hPt
    have hnotmem : P.asIdeal ∉ p.primesOver (InfinityIntegers F K) := by
      intro hmem
      apply hPt
      rw [ht_def, Finset.mem_image]
      exact ⟨⟨P, (Ideal.liesOver_iff_dvd_map (p := p) (P := P.asIdeal)
        hmem.1.ne_top).mp hmem.2⟩, Finset.mem_univ _, rfl⟩
    have hzero : infinityPrincipalDivisorFinsupp F K (infinityCoord F K) P = 0 := by
      rw [infinityPrincipalDivisorFinsupp_apply,
        infinityPrincipalDivisor_infinityCoord_eq F K P]
      have hnotmem' : P.asIdeal ∉
          (Ideal.span {infinityChartX F K}).primesOver (InfinityIntegers F K) := by
        rwa [hp_def] at hnotmem
      exact infinityOrder_infinityCoord_eq_zero_of_not_mem F K P hnotmem'
    exact (Finsupp.mem_support_iff.mp hP) hzero
  have hterm : ∀ P ∈ t,
      infinityPrincipalDivisor F K (infinityCoord F K) P * (infinityDegree F K P : ℤ)
        = (P.asIdeal.ramificationIdx ↥(infinityPolynomials F K) : ℤ) *
            (P.asIdeal.inertiaDeg ↥(infinityPolynomials F K) : ℤ) := by
    intro P hP
    have hmem := hmem_of_mem_t P hP
    have hmem' : P.asIdeal ∈
        (Ideal.span {infinityChartX F K}).primesOver (InfinityIntegers F K) := by
      rwa [hp_def] at hmem
    rw [infinityPrincipalDivisor_infinityCoord_eq F K P,
      infinityOrder_infinityCoord_eq_ramificationIdx F K P hmem',
      infinityDegree_eq_inertiaDeg F K P hmem']
  calc infinityPrincipalDivisorDegree F K (infinityCoord F K)
      = ∑ P ∈ t, infinityPrincipalDivisor F K (infinityCoord F K) P *
          (infinityDegree F K P : ℤ) := by
        rw [infinityPrincipalDivisorDegree, infinityDivisorDegree]
        exact Finsupp.sum_of_support_subset _ hsupport _ (by intro P _; simp)
    _ = ∑ v : {v : InfinityPlace F K //
            v.asIdeal ∣ p.map (algebraMap ↥(infinityPolynomials F K)
              (InfinityIntegers F K))},
          infinityPrincipalDivisor F K (infinityCoord F K) v.1 *
            (infinityDegree F K v.1 : ℤ) := by
        rw [ht_def]
        rw [Finset.sum_image (f := fun P =>
          infinityPrincipalDivisor F K (infinityCoord F K) P * (infinityDegree F K P : ℤ))
          (s := Finset.univ)
          (g := fun v : {v : InfinityPlace F K //
            v.asIdeal ∣ p.map (algebraMap ↥(infinityPolynomials F K)
              (InfinityIntegers F K))} => v.1)
          (by
            intro x _ y _ hxy
            exact Subtype.ext hxy)]
    _ = ∑ q : p.primesOver (InfinityIntegers F K),
          infinityPrincipalDivisor F K (infinityCoord F K) (e.symm q).1 *
            (infinityDegree F K (e.symm q).1 : ℤ) := by
        refine Fintype.sum_equiv e _ _ ?_
        intro v
        rw [Equiv.symm_apply_apply]
    _ = ∑ q : p.primesOver (InfinityIntegers F K),
          (q.1.ramificationIdx ↥(infinityPolynomials F K) : ℤ) *
            (q.1.inertiaDeg ↥(infinityPolynomials F K) : ℤ) := by
        refine Finset.sum_congr rfl ?_
        intro q _
        have hPq : (e.symm q).1.asIdeal = q.1 := by
          have h2 := congrArg Subtype.val (e.apply_symm_apply q)
          rwa [IsDedekindDomain.HeightOneSpectrum.equivPrimesOver_apply
            (B := InfinityIntegers F K) (p := p) hp0 (e.symm q)] at h2
        have hmem_t : (e.symm q).1 ∈ t := by
          rw [ht_def, Finset.mem_image]
          exact ⟨e.symm q, Finset.mem_univ _, rfl⟩
        rw [← hPq]
        exact hterm (e.symm q).1 hmem_t
    _ = ((∑ q : p.primesOver (InfinityIntegers F K),
          q.1.ramificationIdx ↥(infinityPolynomials F K) *
            q.1.inertiaDeg ↥(infinityPolynomials F K) : ℕ) : ℤ) := by
        rw [Nat.cast_sum]
        exact Finset.sum_congr rfl fun q _ => (Nat.cast_mul _ _).symm
    _ = (Module.finrank ↥(infinityPolynomials F K) (InfinityIntegers F K) : ℤ) := by
        rw [Ideal.sum_ramification_inertia_eq_finrank (p := p) (S := InfinityIntegers F K)]
    _ = (Module.finrank ↥(infinityChartField F K) K : ℤ) := by
        rw [@IsIntegralClosure.rank
          ↥(infinityPolynomials F K) ↥(infinityChartField F K)
          (inferInstance : CommRing ↥(infinityPolynomials F K))
          (inferInstance : Field ↥(infinityChartField F K))
          (inferInstance : Algebra ↥(infinityPolynomials F K) ↥(infinityChartField F K))
          (inferInstance : IsFractionRing ↥(infinityPolynomials F K) ↥(infinityChartField F K))
          K (inferInstance : Field K)
          (InfinityIntegers F K)
          (inferInstance : CommRing (InfinityIntegers F K))
          (inferInstance : Algebra ↥(infinityChartField F K) K)
          (inferInstance : Algebra ↥(infinityPolynomials F K) K)
          (infinityChart_tower F K)
          (inferInstance : Algebra (InfinityIntegers F K) K)
          (inferInstance : IsIntegralClosure (InfinityIntegers F K) ↥(infinityPolynomials F K) K)
          (inferInstance : Algebra ↥(infinityPolynomials F K) (InfinityIntegers F K))
          (inferInstance : IsScalarTower ↥(infinityPolynomials F K) (InfinityIntegers F K) K)
          (inferInstance : FiniteDimensional ↥(infinityChartField F K) K)
          (inferInstance : IsDomain ↥(infinityPolynomials F K))
          (inferInstance : Algebra.IsSeparable ↥(infinityChartField F K) K)
          (inferInstance : IsPrincipalIdealRing ↥(infinityPolynomials F K))
          hTorsionK]

/-- 无穷远主除子 `X⁻¹` 的次数等于函数域次数。 -/
theorem infinityPrincipalDivisorDegree_functionFieldXInv :
    infinityPrincipalDivisorDegree F K (functionFieldXInv F K) =
      (Module.finrank ↥(infinityChartField F K) K : ℤ) := by
  conv_lhs => rw [← infinityCoord_eq]
  exact infinityPrincipalDivisorDegree_infinityCoord F K

/-- 无穷远主除子 `X` 的次数等于负的函数域次数。 -/
theorem infinityPrincipalDivisorDegree_functionFieldX :
    infinityPrincipalDivisorDegree F K (functionFieldX F K) =
      -(Module.finrank ↥(infinityChartField F K) K : ℤ) := by
  have h : infinityPrincipalDivisorFinsupp F K (functionFieldX F K) =
      -infinityPrincipalDivisorFinsupp F K (functionFieldXInv F K) := by
    apply Finsupp.ext
    intro P
    rw [infinityPrincipalDivisorFinsupp_apply, Finsupp.neg_apply,
      infinityPrincipalDivisorFinsupp_apply]
    have hx : functionFieldX F K = (functionFieldXInv F K)⁻¹ := by
      rw [functionFieldXInv, inv_inv]
    rw [hx, infinityPrincipalDivisor_inv]
    rfl
  rw [infinityPrincipalDivisorDegree, h, infinityDivisorDegree_neg]
  rw [show -infinityDivisorDegree F K
      (infinityPrincipalDivisorFinsupp F K (functionFieldXInv F K)) =
      -infinityPrincipalDivisorDegree F K (functionFieldXInv F K) from rfl]
  rw [infinityPrincipalDivisorDegree_functionFieldXInv]

/-- 无穷远图表域与标准函数域在 `K` 上的次数相同。 -/
theorem finrank_infinityChartField_eq :
    Module.finrank ↥(infinityChartField F K) K = Module.finrank F⟮X⟯ K := by
  let e : F⟮X⟯ ≃ₐ[F] ↥(infinityChartField F K) :=
    (standardChartAlgEquiv F K).trans
      (IntermediateField.equivOfEq (infinityChartField_eq_standard F K)).symm
  have hc : (algebraMap ↥(infinityChartField F K) K).comp e.toRingHom =
      (RingEquiv.refl K).toRingHom.comp (algebraMap F⟮X⟯ K) := by
    apply RingHom.ext
    intro x
    change algebraMap ↥(infinityChartField F K) K (e x) = algebraMap F⟮X⟯ K x
    have h := RingHom.congr_fun (standardChart_algebraMap_comp F K) x
    exact h
  exact (Algebra.finrank_eq_of_equiv_equiv e.toRingEquiv (RingEquiv.refl K) hc).symm

/-- 无穷远处 `X` 的主除子次数等于 `-[K : F(X)]`。 -/
theorem infinityPrincipalDivisorDegree_functionFieldX_eq :
    infinityPrincipalDivisorDegree F K (functionFieldX F K) =
      -(Module.finrank F⟮X⟯ K : ℤ) := by
  rw [infinityPrincipalDivisorDegree_functionFieldX, finrank_infinityChartField_eq]

end FormalDerivative
