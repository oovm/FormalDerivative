import FormalDerivativeRiemann.FunctionFieldZetaEulerGeneral
import FormalDerivativeElementary.FunctionField.RiemannRochFinite

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 固定次数的有效除子有限类型

Euler 乘积的第 `n` 个系数应是次数为 `n` 的有效除子数。为避免两图中零真实权重
的无穷远副本导致无限多个候选，位置按次数 `d ≤ n` 显式索引：

`AllowedPlace F K n = Σ d : Fin(n+1), places_d ⊕ infinityZeroPlaces_d`。

每个位置带正次数 `d`，其系数取 `Fin(n+1)`。若总次数为 `n`，任何系数都不会超过
`n`，所以这是有效除子的完整有限编码。本文件只建立有限类型与次数记账，
不涉及理想类、主除子商或 ζ 有理性。
-/

namespace FormalDerivativeRiemann
namespace GeneralFunctionField

open FunctionField FormalDerivative
open scoped BigOperators Polynomial RatFunc

variable (F K : Type*) [Field F] [Fintype F] [DecidableEq F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

/-- 次数至多 `n` 的允许位置索引。 -/
def AllowedPlace (F K : Type*) [Field F] [Fintype F] [DecidableEq F] [Field K]
    [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
    [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
    [Algebra F K] [IsScalarTower F F⟮X⟯ K] (n : ℕ) : Type _ :=
  Σ d : Fin (n + 1),
    ↥(placesOfDegree F K d.val) ⊕ ↥(infinityZeroPlacesOfDegree F K d.val)

noncomputable instance fintypeAllowedPlace {F K : Type*}
    [Field F] [Fintype F] [DecidableEq F] [Field K]
    [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
    [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
    [Algebra F K] [IsScalarTower F F⟮X⟯ K] (n : ℕ) : Fintype (AllowedPlace F K n) := by
  classical
  unfold AllowedPlace
  infer_instance

/-- 允许位置的几何次数。 -/
noncomputable def AllowedPlace.degree {n : ℕ} (P : AllowedPlace F K n) : ℕ :=
  P.1.val

theorem AllowedPlace.degree_pos {n : ℕ} (P : AllowedPlace F K n) :
    0 < P.degree := by
  rcases P with ⟨d, Q | Q⟩
  · have hQ := Q.property
    rw [Set.mem_setOf_eq] at hQ
    change 0 < d.val
    rw [← hQ]
    exact FormalDerivative.placeDegree_pos F K Q
  · have hQ := Q.property.2
    change 0 < d.val
    rw [← hQ]
    exact infinityDegree_pos_of_overZero F K Q Q.property.1

/-- 固定总次数上界内的有效除子：每个位置的重数至多 `n`。 -/
def BoundedEffectiveDivisor (n : ℕ) := AllowedPlace F K n → Fin (n + 1)

noncomputable instance fintypeBoundedEffectiveDivisor (n : ℕ) :
    Fintype (BoundedEffectiveDivisor F K n) := by
  classical
  unfold BoundedEffectiveDivisor
  infer_instance

/-- 有效除子的次数 `Σ a_P deg P`。 -/
noncomputable def boundedDivisorDegree {n : ℕ}
    (D : BoundedEffectiveDivisor F K n) : ℕ :=
  ∑ P, (D P).val * P.degree

/-- 次数恰为 `n` 的有效除子。 -/
def EffectiveDivisorsOfDegree (n : ℕ) :=
  {D : BoundedEffectiveDivisor F K n // boundedDivisorDegree F K D = n}

noncomputable instance fintypeEffectiveDivisorsOfDegree (n : ℕ) :
    Fintype (EffectiveDivisorsOfDegree F K n) := by
  classical
  unfold EffectiveDivisorsOfDegree
  infer_instance

/-- 零除子的次数为零。 -/
theorem boundedDivisorDegree_zero (n : ℕ) :
    boundedDivisorDegree F K (fun _ : AllowedPlace F K n => (0 : Fin (n + 1))) = 0 := by
  simp [boundedDivisorDegree]

/-! ## 到真实位置除子的嵌入 -/

/-- 允许位置对应的两图完整位置。 -/
noncomputable def AllowedPlace.place {n : ℕ} (P : AllowedPlace F K n) :
    FormalDerivative.Place F K :=
  match P with
  | ⟨_, Sum.inl Q⟩ => Sum.inl Q.1
  | ⟨_, Sum.inr Q⟩ => Sum.inr Q.1

/-- 允许位置的几何次数就是其真实位置权重。 -/
@[simp]
theorem truePlaceDegree_AllowedPlace_place {n : ℕ} (P : AllowedPlace F K n) :
    FormalDerivative.truePlaceDegree F K P.place = (P.degree : ℤ) := by
  rcases P with ⟨d, Q | Q⟩
  · rw [AllowedPlace.place, FormalDerivative.truePlaceDegree_inl]
    exact_mod_cast Q.property
  · have hzero : Q.1.asIdeal ∈
        (Ideal.span {FormalDerivative.infinityChartX F K}).primesOver
          (FormalDerivative.InfinityIntegers F K) := Q.property.1
    rw [AllowedPlace.place, FormalDerivative.truePlaceDegree_inr, if_pos hzero]
    exact_mod_cast Q.property.2

/-- 不同的允许位置不会映成同一个完整位置。

次数指标 `d` 也由剩余次数唯一恢复，因此即使 `Sigma` 的第一个分量出现在
依赖类型中，也不会遗漏这一层的相等性。 -/
theorem AllowedPlace.place_injective {n : ℕ} :
    Function.Injective (AllowedPlace.place F K (n := n)) := by
  intro P R hPR
  have hdeg : P.degree = R.degree := by
    have h := congrArg (FormalDerivative.truePlaceDegree F K) hPR
    rw [truePlaceDegree_AllowedPlace_place,
      truePlaceDegree_AllowedPlace_place] at h
    exact_mod_cast h
  rcases P with ⟨d, Q | Q⟩ <;> rcases R with ⟨e, S | S⟩
  · have hQS : Q.1 = S.1 := by
      exact Sum.inl_injective hPR
    have hde : d = e := Fin.ext (by simpa [AllowedPlace.degree] using hdeg)
    subst e
    have hQS' : Q = S := Subtype.ext hQS
    subst S
    rfl
  · exact (Sum.inl_ne_inr hPR).elim
  · exact (Sum.inr_ne_inl hPR).elim
  · have hQS : Q.1 = S.1 := by
      exact Sum.inr_injective hPR
    have hde : d = e := Fin.ext (by simpa [AllowedPlace.degree] using hdeg)
    subst e
    have hQS' : Q = S := Subtype.ext hQS
    subst S
    rfl

/-- 把有限编码展开为有限支撑的整数除子。 -/
noncomputable def boundedDivisor {n : ℕ} (D : BoundedEffectiveDivisor F K n) :
    FormalDerivative.Place F K →₀ ℤ :=
  Finsupp.mapDomain (AllowedPlace.place F K)
    (Finsupp.equivFunOnFinite.symm fun P => ((D P).val : ℤ))

/-- 映射后的除子在原允许位置上的系数就是编码中的重数。 -/
theorem boundedDivisor_apply_AllowedPlace_place {n : ℕ}
    (D : BoundedEffectiveDivisor F K n) (P : AllowedPlace F K n) :
    boundedDivisor F K D P.place = (D P).val := by
  rw [boundedDivisor,
    Finsupp.mapDomain_apply_of_injective (AllowedPlace.place_injective F K),
    Finsupp.coe_equivFunOnFinite_symm]

/-- 展开后的除子在所有位置上非负。 -/
theorem boundedDivisor_nonneg {n : ℕ} (D : BoundedEffectiveDivisor F K n)
    (P : FormalDerivative.Place F K) : 0 ≤ boundedDivisor F K D P := by
  by_cases hP : P ∈ Set.range (AllowedPlace.place F K (n := n))
  · rcases hP with ⟨A, rfl⟩
    rw [boundedDivisor_apply_AllowedPlace_place]
    exact Int.natCast_nonneg _
  · rw [boundedDivisor, Finsupp.mapDomain_of_notMem_range _ _ hP]

/-- 除子展开保持真实次数。 -/
theorem trueDegreeOf_boundedDivisor {n : ℕ} (D : BoundedEffectiveDivisor F K n) :
    FormalDerivative.trueDegreeOf F K (boundedDivisor F K D) =
      (boundedDivisorDegree F K D : ℤ) := by
  rw [FormalDerivative.trueDegreeOf, boundedDivisor,
    Finsupp.sum_mapDomain_index_inj (AllowedPlace.place_injective F K)]
  rw [Finsupp.sum_fintype _ _ (by simp)]
  simp only [Finsupp.coe_equivFunOnFinite_symm,
    truePlaceDegree_AllowedPlace_place]
  norm_cast

/-- 除子展开在有限编码上是单射。 -/
theorem boundedDivisor_injective {n : ℕ} :
    Function.Injective (boundedDivisor F K (n := n)) := by
  intro D E hDE
  funext P
  apply Fin.ext
  have h := congrArg (fun G => G P.place) hDE
  rw [boundedDivisor_apply_AllowedPlace_place,
    boundedDivisor_apply_AllowedPlace_place] at h
  exact_mod_cast h

/-- 固定次数有效除子到真实除子的映射也是单射。 -/
theorem effectiveDivisorsOfDegree_boundedDivisor_injective {n : ℕ} :
    Function.Injective (fun D : EffectiveDivisorsOfDegree F K n =>
      boundedDivisor F K D.1) := by
  intro D E hDE
  exact Subtype.ext (boundedDivisor_injective F K hDE)

end GeneralFunctionField
end FormalDerivativeRiemann
