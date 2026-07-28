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

/-- 固定次数的允许位置与该次数的两类真实位置等价。 -/
noncomputable def allowedPlaceDegreeEquiv {n d : ℕ} (hdn : d ≤ n) :
    {P : AllowedPlace F K n // P.degree = d} ≃
      ↥(placesOfDegree F K d) ⊕ ↥(infinityZeroPlacesOfDegree F K d) where
  toFun P := by
    obtain ⟨⟨i, Q | Q⟩, hdeg⟩ := P
    · subst d
      exact Sum.inl Q
    · subst d
      exact Sum.inr Q
  invFun Q :=
    match Q with
    | Sum.inl Q => ⟨⟨⟨d, Nat.lt_succ_of_le hdn⟩, Sum.inl Q⟩, rfl⟩
    | Sum.inr Q => ⟨⟨⟨d, Nat.lt_succ_of_le hdn⟩, Sum.inr Q⟩, rfl⟩
  left_inv P := by
    obtain ⟨⟨i, Q | Q⟩, hdeg⟩ := P
    · subst d
      rfl
    · subst d
      rfl
  right_inv Q := by
    rcases Q with Q | Q <;> rfl

/-- 全部允许位置按次数求和。 -/
theorem card_allowedPlace (n : ℕ) :
    Fintype.card (AllowedPlace F K n) =
      ∑ d : Fin (n + 1), placeCount F K d.val := by
  simp [AllowedPlace, placeCount, Fintype.card_sigma]

/-- 固定次数的允许位置数就是 `placeCount d`。 -/
theorem card_allowedPlaceDegree {n d : ℕ} (hdn : d ≤ n) :
    Fintype.card {P : AllowedPlace F K n // P.degree = d} = placeCount F K d := by
  rw [Fintype.card_congr (allowedPlaceDegreeEquiv F K hdn), Fintype.card_sum]
  rfl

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

/-! ## 对真实有效除子的完备性 -/

/-- 单个位置对真实次数的贡献不超过整个非负除子的次数。 -/
theorem coeff_mul_truePlaceDegree_le_trueDegreeOf
    {G : FormalDerivative.Place F K →₀ ℤ} (hG : ∀ P, 0 ≤ G P)
    (P : FormalDerivative.Place F K) :
    G P * FormalDerivative.truePlaceDegree F K P ≤
      FormalDerivative.trueDegreeOf F K G := by
  by_cases hGP : G P = 0
  · rw [hGP, zero_mul]
    exact FormalDerivative.trueDegreeOf_nonneg F K hG
  · rw [FormalDerivative.trueDegreeOf]
    change G P * FormalDerivative.truePlaceDegree F K P ≤
      ∑ Q ∈ G.support, G Q * FormalDerivative.truePlaceDegree F K Q
    exact Finset.single_le_sum
      (f := fun Q => G Q * FormalDerivative.truePlaceDegree F K Q)
      (s := G.support)
      (fun Q _ => mul_nonneg (hG Q) (FormalDerivative.truePlaceDegree_nonneg F K Q))
      (Finsupp.mem_support_iff.mpr hGP)

/-- 在总次数为 `n` 的非负除子中，非零系数所在的正权重位置必被有限编码覆盖。 -/
theorem mem_range_AllowedPlace_place_of_ne_zero
    {n : ℕ} {G : FormalDerivative.Place F K →₀ ℤ}
    (hGnonneg : ∀ P, 0 ≤ G P)
    (hGzero : ∀ P, FormalDerivative.truePlaceDegree F K P = 0 → G P = 0)
    (hGdeg : FormalDerivative.trueDegreeOf F K G = n)
    {Q : FormalDerivative.Place F K} (hGQ : G Q ≠ 0) :
    Q ∈ Set.range (AllowedPlace.place F K (n := n)) := by
  have hbound := coeff_mul_truePlaceDegree_le_trueDegreeOf F K hGnonneg Q
  rw [hGdeg] at hbound
  have hQnonneg := hGnonneg Q
  have hQpos : 0 < FormalDerivative.truePlaceDegree F K Q := by
    by_contra h
    have hQzero : FormalDerivative.truePlaceDegree F K Q = 0 := by
      linarith [FormalDerivative.truePlaceDegree_nonneg F K Q]
    exact hGQ (hGzero Q hQzero)
  have hQle : FormalDerivative.truePlaceDegree F K Q ≤ (n : ℤ) := by
    by_contra h
    have hGn : 1 ≤ G Q := by omega
    have hprod : FormalDerivative.truePlaceDegree F K Q ≤
        G Q * FormalDerivative.truePlaceDegree F K Q := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hGn) (le_of_lt hQpos)]
    linarith
  rcases Q with Q | Q
  · let d := placeDegree F K Q
    have hdpos : 0 < d := placeDegree_pos F K Q
    have hdn : d ≤ n := by
      exact_mod_cast (by simpa [d] using hQle)
    refine ⟨⟨⟨d, Nat.lt_succ_of_le hdn⟩, Sum.inl ⟨Q, rfl⟩⟩, ?_⟩
    rfl
  · by_cases hzero : infinityOverZero F K Q
    · let d := infinityDegree F K Q
      have hdpos : 0 < d := infinityDegree_pos_of_overZero F K Q hzero
      have hdn : d ≤ n := by
        classical
        have hmem : Q.asIdeal ∈
            (Ideal.span {FormalDerivative.infinityChartX F K}).primesOver
              (FormalDerivative.InfinityIntegers F K) := hzero
        have hQle' : (infinityDegree F K Q : ℤ) ≤ (n : ℤ) := by
          have hif : (if Q.asIdeal ∈
              (Ideal.span {FormalDerivative.infinityChartX F K}).primesOver
                (FormalDerivative.InfinityIntegers F K)
              then (infinityDegree F K Q : ℤ) else 0) ≤ (n : ℤ) := by
            simpa only [FormalDerivative.truePlaceDegree_inr] using hQle
          simpa only [if_pos hmem] using hif
        exact_mod_cast hQle'
      refine ⟨⟨⟨d, Nat.lt_succ_of_le hdn⟩,
        Sum.inr ⟨Q, ⟨hzero, rfl⟩⟩⟩, ?_⟩
      rfl
    · have hQzero : FormalDerivative.truePlaceDegree F K (Sum.inr Q) = 0 := by
        rw [FormalDerivative.truePlaceDegree_inr]
        simp only [infinityOverZero] at hzero
        rw [if_neg hzero]
      exact (hGQ (hGzero (Sum.inr Q) hQzero)).elim

/-- 每个允许的真实有效除子都有固定次数有限类型中的编码。 -/
theorem exists_effectiveDivisorOfDegree_of_trueDegreeOf_eq
    {n : ℕ} {G : FormalDerivative.Place F K →₀ ℤ}
    (hGnonneg : ∀ P, 0 ≤ G P)
    (hGzero : ∀ P, FormalDerivative.truePlaceDegree F K P = 0 → G P = 0)
    (hGdeg : FormalDerivative.trueDegreeOf F K G = n) :
    ∃ D : EffectiveDivisorsOfDegree F K n, boundedDivisor F K D.1 = G := by
  have hcoeff_le (A : AllowedPlace F K n) : G A.place ≤ (n : ℤ) := by
    have hbound := coeff_mul_truePlaceDegree_le_trueDegreeOf F K hGnonneg A.place
    rw [hGdeg, truePlaceDegree_AllowedPlace_place] at hbound
    have hApos : 0 < A.degree := A.degree_pos
    have hmono : G A.place * 1 ≤ G A.place * (A.degree : ℤ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hApos) (hGnonneg A.place)
    simp only [mul_one] at hmono
    exact hmono.trans hbound
  let D0 : BoundedEffectiveDivisor F K n := fun A =>
    ⟨(G A.place).toNat, by
      have hnonneg := hGnonneg A.place
      have htoNat : ((G A.place).toNat : ℤ) = G A.place :=
        Int.toNat_of_nonneg hnonneg
      have hle := hcoeff_le A
      omega⟩
  have hmap : boundedDivisor F K D0 = G := by
    ext Q
    by_cases hQ : Q ∈ Set.range (AllowedPlace.place F K (n := n))
    · rcases hQ with ⟨A, rfl⟩
      rw [boundedDivisor_apply_AllowedPlace_place]
      exact Int.toNat_of_nonneg (hGnonneg A.place)
    · rw [boundedDivisor, Finsupp.mapDomain_of_notMem_range _ _ hQ]
      by_contra hGQ
      exact hQ (mem_range_AllowedPlace_place_of_ne_zero F K
        hGnonneg hGzero hGdeg (Ne.symm hGQ))
  have hdegree : boundedDivisorDegree F K D0 = n := by
    have h := trueDegreeOf_boundedDivisor F K D0
    rw [hmap, hGdeg] at h
    exact_mod_cast h.symm
  exact ⟨⟨D0, hdegree⟩, hmap⟩

/-- 无冗余的真实有效除子：逐点非负，且两图重复的零权重副本系数为零。 -/
def IsTrueEffectiveDivisor (G : FormalDerivative.Place F K →₀ ℤ) : Prop :=
  (∀ P, 0 ≤ G P) ∧
    ∀ P, FormalDerivative.truePlaceDegree F K P = 0 → G P = 0

/-- 次数恰为 `n` 的无冗余真实有效除子。 -/
def TrueEffectiveDivisorsOfDegree (n : ℕ) :=
  {G : FormalDerivative.Place F K →₀ ℤ //
    IsTrueEffectiveDivisor F K G ∧ FormalDerivative.trueDegreeOf F K G = n}

/-- 有限编码在零权重位置上自动为零。 -/
theorem boundedDivisor_eq_zero_of_truePlaceDegree_eq_zero {n : ℕ}
    (D : BoundedEffectiveDivisor F K n) {P : FormalDerivative.Place F K}
    (hP : FormalDerivative.truePlaceDegree F K P = 0) :
    boundedDivisor F K D P = 0 := by
  by_cases hrange : P ∈ Set.range (AllowedPlace.place F K (n := n))
  · rcases hrange with ⟨A, rfl⟩
    rw [truePlaceDegree_AllowedPlace_place] at hP
    have hA := A.degree_pos
    omega
  · rw [boundedDivisor, Finsupp.mapDomain_of_notMem_range _ _ hrange]

/-- 有限编码与真实有效除子的规范等价。 -/
noncomputable def effectiveDivisorsEquiv (n : ℕ) :
    EffectiveDivisorsOfDegree F K n ≃ TrueEffectiveDivisorsOfDegree F K n where
  toFun D := by
    refine ⟨boundedDivisor F K D.1, ⟨boundedDivisor_nonneg F K D.1, ?_⟩, ?_⟩
    · intro P hP
      exact boundedDivisor_eq_zero_of_truePlaceDegree_eq_zero F K D.1 hP
    · rw [trueDegreeOf_boundedDivisor]
      exact_mod_cast D.2
  invFun G :=
    Classical.choose (exists_effectiveDivisorOfDegree_of_trueDegreeOf_eq F K
      G.2.1.1 G.2.1.2 G.2.2)
  left_inv D := by
    apply Subtype.ext
    apply boundedDivisor_injective F K
    exact Classical.choose_spec (exists_effectiveDivisorOfDegree_of_trueDegreeOf_eq F K
      (boundedDivisor_nonneg F K D.1)
      (fun P hP => boundedDivisor_eq_zero_of_truePlaceDegree_eq_zero F K D.1 hP)
      (by rw [trueDegreeOf_boundedDivisor]; exact_mod_cast D.2))
  right_inv G := by
    apply Subtype.ext
    exact Classical.choose_spec (exists_effectiveDivisorOfDegree_of_trueDegreeOf_eq F K
      G.2.1.1 G.2.1.2 G.2.2)

noncomputable instance fintypeTrueEffectiveDivisorsOfDegree (n : ℕ) :
    Fintype (TrueEffectiveDivisorsOfDegree F K n) :=
  Fintype.ofEquiv _ (effectiveDivisorsEquiv F K n)

/-- 两类有效除子的基数相同。 -/
theorem card_trueEffectiveDivisorsOfDegree (n : ℕ) :
    Fintype.card (TrueEffectiveDivisorsOfDegree F K n) =
      Fintype.card (EffectiveDivisorsOfDegree F K n) :=
  Fintype.card_congr (effectiveDivisorsEquiv F K n).symm

end GeneralFunctionField
end FormalDerivativeRiemann
