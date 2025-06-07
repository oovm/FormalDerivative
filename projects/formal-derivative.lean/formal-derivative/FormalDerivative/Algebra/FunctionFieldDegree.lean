import FormalDerivative.Algebra.FunctionFieldInfinity
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.DedekindDomain.IntegralClosure

/-!
# 位置的阶与分歧指数

本文件把有限位置处的阶 `placeOrder` 与 Mathlib 的分歧指数 `Ideal.ramificationIdx`
连接起来，为乘积公式与 Mason–Stothers 的次数预算做准备。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors
open Polynomial FunctionField

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

/-- 标准坐标等于整数环中 `X` 的像。 -/
theorem functionFieldX_eq_algebraMap_X :
    functionFieldX F K =
      algebraMap (ringOfIntegers F K) K
        (algebraMap F[X] (ringOfIntegers F K) Polynomial.X) := by
  rw [functionFieldX, ← RatFunc.algebraMap_X]
  rw [← IsScalarTower.algebraMap_apply F[X] F⟮X⟯ K]
  rw [← IsScalarTower.algebraMap_apply F[X] (ringOfIntegers F K) K]

/-- 有限位置处 `x` 的阶等于分歧指数。 -/
theorem placeOrder_functionFieldX_eq_ramificationIdx (P : FinitePlace F K)
    (hP : P.asIdeal ∈
      (Ideal.span {(Polynomial.X : Polynomial F)}).primesOver (ringOfIntegers F K)) :
    placeOrder F K P (functionFieldX F K) =
      (P.asIdeal.ramificationIdx (Polynomial F) : ℤ) := by
  rw [functionFieldX_eq_algebraMap_X]
  have hX : algebraMap F[X] (ringOfIntegers F K) (Polynomial.X : Polynomial F) ≠ 0 := by
    intro h
    have h2 : algebraMap (ringOfIntegers F K) K
        (algebraMap F[X] (ringOfIntegers F K) (Polynomial.X : Polynomial F)) = 0 := by
      rw [h, map_zero]
    rw [← IsScalarTower.algebraMap_apply F[X] (ringOfIntegers F K) K] at h2
    have h3 : algebraMap F[X] K (Polynomial.X : Polynomial F) = functionFieldX F K := by
      rw [functionFieldX, ← RatFunc.algebraMap_X]
      exact IsScalarTower.algebraMap_apply F[X] F⟮X⟯ K _
    rw [h3] at h2
    exact functionFieldX_ne_zero F K h2
  rw [placeOrder_algebraMap_eq_multiplicity F K P hX]
  congr 1
  have hlies : P.asIdeal.LiesOver (Ideal.span {(Polynomial.X : Polynomial F)}) := hP.2
  haveI : P.asIdeal.LiesOver (Ideal.span {(Polynomial.X : Polynomial F)}) := hlies
  have hmap : (Ideal.span {(Polynomial.X : Polynomial F)}).map
      (algebraMap F[X] (ringOfIntegers F K)) ≠ ⊥ := by
    rw [Ideal.map_span, Set.image_singleton]
    intro hbot
    exact hX (Ideal.span_singleton_eq_bot.mp hbot)
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity
    (p := Ideal.span {(Polynomial.X : Polynomial F)}) (q := P.asIdeal) hmap]
  rw [Ideal.map_span, Set.image_singleton]

/-- `F[X] ⧸ (X) ≅ F`：在 `0` 处求值。 -/
noncomputable def quotientSpanXAlgEquiv :
    (Polynomial F ⧸ Ideal.span {(Polynomial.X : Polynomial F)}) ≃ₐ[F] F :=
  (Ideal.quotientEquivAlgOfEq F
    (show Ideal.span {(Polynomial.X : Polynomial F)} =
        Ideal.span {(Polynomial.X : Polynomial F) - Polynomial.C (0 : F)} by
      rw [Polynomial.C_0, sub_zero])).trans
    (Polynomial.quotientSpanXSubCAlgEquiv (0 : F))

/-- 有限位置的剩余次数等于惯性次数。 -/
theorem placeDegree_eq_inertiaDeg (P : FinitePlace F K)
    (hP : P.asIdeal ∈
      (Ideal.span {(Polynomial.X : Polynomial F)}).primesOver (ringOfIntegers F K)) :
    placeDegree F K P = Ideal.inertiaDeg P.asIdeal (Polynomial F) := by
  have hpMax : (Ideal.span {(Polynomial.X : Polynomial F)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X
  haveI : (Ideal.span {(Polynomial.X : Polynomial F)}).IsMaximal := hpMax
  have hqMax : P.asIdeal.IsMaximal := Ideal.isMaximal_of_mem_primesOver hP
  haveI : P.asIdeal.IsMaximal := hqMax
  haveI hlies : P.asIdeal.LiesOver (Ideal.span {(Polynomial.X : Polynomial F)}) := hP.2
  rw [Ideal.inertiaDeg_eq_of_isMaximal
    (p := Ideal.span {(Polynomial.X : Polynomial F)}) (q := P.asIdeal)]
  unfold placeDegree
  symm
  refine Algebra.finrank_eq_of_equiv_equiv (quotientSpanXAlgEquiv F).toRingEquiv
    (RingEquiv.refl _) ?_
  apply Ideal.Quotient.ringHom_ext
  apply Polynomial.ringHom_ext
  · intro a
    change algebraMap F (ringOfIntegers F K ⧸ P.asIdeal)
        (quotientSpanXAlgEquiv F ((Ideal.Quotient.mk
          (Ideal.span {(Polynomial.X : Polynomial F)})) (Polynomial.C a)))
      = algebraMap (F[X] ⧸ Ideal.span {(Polynomial.X : Polynomial F)})
          (ringOfIntegers F K ⧸ P.asIdeal)
          ((Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial F)}))
            (Polynomial.C a))
    rw [quotientSpanXAlgEquiv, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk,
      Polynomial.quotientSpanXSubCAlgEquiv_mk, Polynomial.eval_C]
    rw [show algebraMap (Polynomial F ⧸ Ideal.span {(Polynomial.X : Polynomial F)})
          (ringOfIntegers F K ⧸ P.asIdeal)
          ((Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial F)}))
            (Polynomial.C a))
        = Ideal.Quotient.mk P.asIdeal
          (algebraMap F[X] (ringOfIntegers F K) (Polynomial.C a)) from
      Ideal.quotientMap_mk]
    haveI htowerF : IsScalarTower F F[X] (ringOfIntegers F K) :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    rw [show algebraMap F[X] (ringOfIntegers F K) (Polynomial.C a) =
        algebraMap F (ringOfIntegers F K) a by
      rw [show (Polynomial.C a : Polynomial F) = algebraMap F F[X] a from
        Polynomial.C_eq_algebraMap a]
      rw [← IsScalarTower.algebraMap_apply F F[X] (ringOfIntegers F K)]]
    rw [← Ideal.Quotient.mk_algebraMap F P.asIdeal a]
  · -- `X` 两侧都为 `0`
    change algebraMap F (ringOfIntegers F K ⧸ P.asIdeal)
        (quotientSpanXAlgEquiv F ((Ideal.Quotient.mk
          (Ideal.span {(Polynomial.X : Polynomial F)})) Polynomial.X))
      = algebraMap (F[X] ⧸ Ideal.span {(Polynomial.X : Polynomial F)})
          (ringOfIntegers F K ⧸ P.asIdeal)
          ((Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial F)}))
            Polynomial.X)
    rw [quotientSpanXAlgEquiv, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk,
      Polynomial.quotientSpanXSubCAlgEquiv_mk, Polynomial.eval_X]
    rw [show (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial F)}))
          (Polynomial.X : Polynomial F) = 0 from
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)]
    simp

/-- 整环元素的主理想重数与位置阶一致。 -/
theorem principalDivisor_algebraMap_eq_placeOrder (P : FinitePlace F K)
    {r : ringOfIntegers F K} (hr : r ≠ 0) :
    principalDivisor F K (algebraMap (ringOfIntegers F K) K r) P =
      placeOrder F K P (algebraMap (ringOfIntegers F K) K r) := by
  rw [principalDivisor_apply, placeOrder_algebraMap_eq_multiplicity F K P hr]
  have hrK : algebraMap (ringOfIntegers F K) K r ≠ 0 :=
    (IsFractionRing.injective (ringOfIntegers F K) K).ne hr
  have hspan : FractionalIdeal.spanSingleton (nonZeroDivisors (ringOfIntegers F K))
      (algebraMap (ringOfIntegers F K) K r) ≠ 0 := by
    rwa [Ne, FractionalIdeal.spanSingleton_eq_zero_iff]
  have h_aJ : FractionalIdeal.spanSingleton (nonZeroDivisors (ringOfIntegers F K))
      (algebraMap (ringOfIntegers F K) K r) =
      FractionalIdeal.spanSingleton (nonZeroDivisors (ringOfIntegers F K))
          ((algebraMap (ringOfIntegers F K) K) (1 : ringOfIntegers F K))⁻¹ *
        ↑(Ideal.span {r}) := by
    rw [map_one, inv_one, FractionalIdeal.spanSingleton_one, one_mul,
      FractionalIdeal.coeIdeal_span_singleton]
  rw [FractionalIdeal.count_well_defined (K := K) P hspan h_aJ]
  have hJ : Ideal.span {r} ≠ 0 := by
    simpa [Ideal.span_singleton_eq_bot] using hr
  rw [show (Associates.mk P.asIdeal).count
        (Associates.mk (Ideal.span {r})).factors =
      FractionalIdeal.count K P (↑(Ideal.span {r}) : FractionalIdeal
        (nonZeroDivisors (ringOfIntegers F K)) K) from
    (FractionalIdeal.count_coeIdeal K P hJ).symm]
  rw [show (Associates.mk P.asIdeal).count
        (Associates.mk (Ideal.span {(1 : ringOfIntegers F K)})).factors = 0 from by
    rw [Ideal.span_singleton_one, ← Ideal.one_eq_top, Associates.mk_one,
      Associates.factors_one, Associates.count_zero P.associates_irreducible]]
  rw [Nat.cast_zero, sub_zero]
  -- 最后把 Associates 计数化为重数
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

/-- 不在 `(X)` 之上的有限位置处，`x` 的阶为零。 -/
theorem placeOrder_functionFieldX_eq_zero_of_not_mem (P : FinitePlace F K)
    (hP : P.asIdeal ∉
      (Ideal.span {(Polynomial.X : Polynomial F)}).primesOver (ringOfIntegers F K)) :
    placeOrder F K P (functionFieldX F K) = 0 := by
  rw [functionFieldX_eq_algebraMap_X]
  have hX : algebraMap F[X] (ringOfIntegers F K) (Polynomial.X : Polynomial F) ≠ 0 := by
    intro h
    have h2 : algebraMap (ringOfIntegers F K) K
        (algebraMap F[X] (ringOfIntegers F K) (Polynomial.X : Polynomial F)) = 0 := by
      rw [h, map_zero]
    rw [← IsScalarTower.algebraMap_apply F[X] (ringOfIntegers F K) K] at h2
    have h3 : algebraMap F[X] K (Polynomial.X : Polynomial F) = functionFieldX F K := by
      rw [functionFieldX, ← RatFunc.algebraMap_X]
      exact IsScalarTower.algebraMap_apply F[X] F⟮X⟯ K _
    rw [h3] at h2
    exact functionFieldX_ne_zero F K h2
  rw [placeOrder_algebraMap_eq_multiplicity F K P hX]
  have hnot : ¬ P.asIdeal ∣ Ideal.span
      {algebraMap F[X] (ringOfIntegers F K) (Polynomial.X : Polynomial F)} := by
    intro hdvd
    apply hP
    have hpMax : (Ideal.span {(Polynomial.X : Polynomial F)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X
    haveI : (Ideal.span {(Polynomial.X : Polynomial F)}).IsMaximal := hpMax
    refine ⟨P.isPrime, ?_⟩
    rw [Ideal.liesOver_iff_dvd_map P.isPrime.ne_top]
    rwa [Ideal.map_span, Set.image_singleton]
  rw [multiplicity_eq_zero_of_not_dvd hnot, Nat.cast_zero]

/-- 主除子在标准坐标 `x` 处的值与位置阶一致。 -/
theorem principalDivisor_functionFieldX_eq (P : FinitePlace F K) :
    principalDivisor F K (functionFieldX F K) P =
      placeOrder F K P (functionFieldX F K) := by
  have hX : algebraMap F[X] (ringOfIntegers F K) (Polynomial.X : Polynomial F) ≠ 0 := by
    intro h
    have h2 : algebraMap (ringOfIntegers F K) K
        (algebraMap F[X] (ringOfIntegers F K) (Polynomial.X : Polynomial F)) = 0 := by
      rw [h, map_zero]
    rw [← IsScalarTower.algebraMap_apply F[X] (ringOfIntegers F K) K] at h2
    have h3 : algebraMap F[X] K (Polynomial.X : Polynomial F) = functionFieldX F K := by
      rw [functionFieldX, ← RatFunc.algebraMap_X]
      exact IsScalarTower.algebraMap_apply F[X] F⟮X⟯ K _
    rw [h3] at h2
    exact functionFieldX_ne_zero F K h2
  rw [functionFieldX_eq_algebraMap_X]
  exact principalDivisor_algebraMap_eq_placeOrder F K P hX

/-- 标准坐标的主除子次数等于函数域次数。

有限位置中只有 `(X)` 之上的位置对 `x = X` 的主除子有贡献；每个这样的位置贡献
分歧指数乘以惯性次数，其总和由 `Ideal.sum_ramification_inertia_eq_finrank` 给出
`[K : F(X)]`。 -/
theorem principalDivisorDegree_functionFieldX :
    principalDivisorDegree F K (functionFieldX F K) = (Module.finrank F⟮X⟯ K : ℤ) := by
  classical
  set p : Ideal (Polynomial F) := Ideal.span {(Polynomial.X : Polynomial F)} with hp_def
  have hp0 : p ≠ 0 := by
    rw [hp_def]
    intro h
    exact Polynomial.X_ne_zero (Ideal.span_singleton_eq_bot.mp h)
  haveI hpMax : p.IsMaximal := by
    rw [hp_def]
    exact PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X
  have hXne : algebraMap F[X] (ringOfIntegers F K) (Polynomial.X : Polynomial F) ≠ 0 := by
    intro h
    have h2 : algebraMap (ringOfIntegers F K) K
        (algebraMap F[X] (ringOfIntegers F K) (Polynomial.X : Polynomial F)) = 0 := by
      rw [h, map_zero]
    rw [← IsScalarTower.algebraMap_apply F[X] (ringOfIntegers F K) K] at h2
    have h3 : algebraMap F[X] K (Polynomial.X : Polynomial F) = functionFieldX F K := by
      rw [functionFieldX, ← RatFunc.algebraMap_X]
      exact IsScalarTower.algebraMap_apply F[X] F⟮X⟯ K _
    rw [h3] at h2
    exact functionFieldX_ne_zero F K h2
  -- 整数环在 `F[X]` 上有限、无挠且自由，从而平坦
  haveI hTorsion : Module.IsTorsionFree (Polynomial F) (ringOfIntegers F K) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      (ringOfIntegers.algebraMap_injective F K)
  haveI hTorsionK : Module.IsTorsionFree (Polynomial F) K :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      (FunctionField.algebraMap_injective F K)
  haveI hFinite : Module.Finite (Polynomial F) (ringOfIntegers F K) :=
    IsIntegralClosure.finite (Polynomial F) F⟮X⟯ K (ringOfIntegers F K)
  haveI hFree : Module.Free (Polynomial F) (ringOfIntegers F K) :=
    IsIntegralClosure.module_free (Polynomial F) F⟮X⟯ K (ringOfIntegers F K)
  -- `(X)` 之上的位置与 `(X)` 的素理想一一对应
  let e := IsDedekindDomain.HeightOneSpectrum.equivPrimesOver
    (A := Polynomial F) (p := p) (B := ringOfIntegers F K) hp0
  letI : Fintype {v : FinitePlace F K //
      v.asIdeal ∣ p.map (algebraMap (Polynomial F) (ringOfIntegers F K))} :=
    Fintype.ofEquiv _ e.symm
  set t : Finset (FinitePlace F K) :=
    Finset.univ.image
      (fun v : {v : FinitePlace F K //
        v.asIdeal ∣ p.map (algebraMap (Polynomial F) (ringOfIntegers F K))} => v.1)
    with ht_def
  -- `t` 中的位置恰是 `(X)` 之上的位置
  have hmem_of_mem_t : ∀ P ∈ t, P.asIdeal ∈ p.primesOver (ringOfIntegers F K) := by
    intro P hP
    rw [ht_def, Finset.mem_image] at hP
    obtain ⟨v, -, rfl⟩ := hP
    exact ⟨v.1.isPrime,
      (Ideal.liesOver_iff_dvd_map (p := p) (P := v.1.asIdeal) v.1.isPrime.ne_top).mpr v.2⟩
  -- 主除子的支撑包含在 `t` 中
  have hsupport : (principalDivisorFinsupp F K (functionFieldX F K)).support ⊆ t := by
    intro P hP
    by_contra hPt
    have hnotmem : P.asIdeal ∉ p.primesOver (ringOfIntegers F K) := by
      intro hmem
      apply hPt
      rw [ht_def, Finset.mem_image]
      exact ⟨⟨P, (Ideal.liesOver_iff_dvd_map (p := p) (P := P.asIdeal) hmem.1.ne_top).mp
        hmem.2⟩, Finset.mem_univ _, rfl⟩
    have hzero : principalDivisorFinsupp F K (functionFieldX F K) P = 0 := by
      rw [principalDivisorFinsupp_apply, principalDivisor_functionFieldX_eq F K P,
        placeOrder_functionFieldX_eq_zero_of_not_mem F K P hnotmem]
    exact (Finsupp.mem_support_iff.mp hP) hzero
  -- 在 `t` 上逐点改写为分歧指数与惯性次数
  have hterm : ∀ P ∈ t,
      principalDivisor F K (functionFieldX F K) P * (placeDegree F K P : ℤ)
        = (P.asIdeal.ramificationIdx (Polynomial F) : ℤ) *
            (P.asIdeal.inertiaDeg (Polynomial F) : ℤ) := by
    intro P hP
    have hmem := hmem_of_mem_t P hP
    rw [principalDivisor_functionFieldX_eq F K P,
      placeOrder_functionFieldX_eq_ramificationIdx F K P hmem,
      placeDegree_eq_inertiaDeg F K P hmem]
  calc principalDivisorDegree F K (functionFieldX F K)
      = ∑ P ∈ t, principalDivisor F K (functionFieldX F K) P *
          (placeDegree F K P : ℤ) := by
        rw [principalDivisorDegree, divisorDegree]
        exact Finsupp.sum_of_support_subset _ hsupport _ (by intro P _; simp)
    _ = ∑ v : {v : FinitePlace F K //
            v.asIdeal ∣ p.map (algebraMap (Polynomial F) (ringOfIntegers F K))},
          principalDivisor F K (functionFieldX F K) v.1 *
            (placeDegree F K v.1 : ℤ) := by
        rw [ht_def]
        rw [Finset.sum_image (f := fun P =>
          principalDivisor F K (functionFieldX F K) P * (placeDegree F K P : ℤ))
          (s := Finset.univ)
          (g := fun v : {v : FinitePlace F K //
            v.asIdeal ∣ p.map (algebraMap (Polynomial F) (ringOfIntegers F K))} => v.1)
          (by
            intro x _ y _ hxy
            exact Subtype.ext hxy)]
    _ = ∑ q : p.primesOver (ringOfIntegers F K),
          principalDivisor F K (functionFieldX F K) (e.symm q).1 *
            (placeDegree F K (e.symm q).1 : ℤ) := by
        refine Fintype.sum_equiv e _ _ ?_
        intro v
        rw [Equiv.symm_apply_apply]
    _ = ∑ q : p.primesOver (ringOfIntegers F K),
          (q.1.ramificationIdx (Polynomial F) : ℤ) *
            (q.1.inertiaDeg (Polynomial F) : ℤ) := by
        refine Finset.sum_congr rfl ?_
        intro q _
        have hPq : (e.symm q).1.asIdeal = q.1 := by
          have h2 := congrArg Subtype.val (e.apply_symm_apply q)
          rwa [IsDedekindDomain.HeightOneSpectrum.equivPrimesOver_apply
            (B := ringOfIntegers F K) (p := p) hp0 (e.symm q)] at h2
        have hmem_t : (e.symm q).1 ∈ t := by
          rw [ht_def, Finset.mem_image]
          exact ⟨e.symm q, Finset.mem_univ _, rfl⟩
        rw [← hPq]
        exact hterm (e.symm q).1 hmem_t
    _ = ((∑ q : p.primesOver (ringOfIntegers F K),
          q.1.ramificationIdx (Polynomial F) *
            q.1.inertiaDeg (Polynomial F) : ℕ) : ℤ) := by
        rw [Nat.cast_sum]
        exact Finset.sum_congr rfl fun q _ => (Nat.cast_mul _ _).symm
    _ = (Module.finrank (Polynomial F) (ringOfIntegers F K) : ℤ) := by
        rw [Ideal.sum_ramification_inertia_eq_finrank (p := p) (S := ringOfIntegers F K)]
    _ = (Module.finrank F⟮X⟯ K : ℤ) := by
        rw [IsIntegralClosure.rank (Polynomial F) F⟮X⟯ K (ringOfIntegers F K)]

end FormalDerivative
