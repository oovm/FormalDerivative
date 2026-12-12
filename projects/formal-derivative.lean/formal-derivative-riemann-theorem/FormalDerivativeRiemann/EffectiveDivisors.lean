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

/-- 零次有效除子类型是单元素类型。 -/
noncomputable instance subsingletonEffectiveDivisorsOfDegree_zero :
    Subsingleton (EffectiveDivisorsOfDegree F K 0) := by
  constructor
  intro D E
  apply Subtype.ext
  funext P
  apply Fin.ext
  have := (D.1 P).isLt
  have := (E.1 P).isLt
  omega

/-- 零次有效除子只有零除子。 -/
theorem card_effectiveDivisorsOfDegree_zero :
    Fintype.card (EffectiveDivisorsOfDegree F K 0) = 1 := by
  exact Fintype.card_eq_one_iff.mpr
    ⟨⟨fun P => 0, boundedDivisorDegree_zero F K 0⟩,
      fun D => Subsingleton.elim D _⟩

/-- 只在 `P` 处取一重的有效除子编码。 -/
noncomputable def singleBoundedDivisor {n : ℕ} (P : AllowedPlace F K n) :
    BoundedEffectiveDivisor F K n := by
  classical
  exact fun A => if A = P then ⟨1, by
    have hp : 0 < P.1.val := P.degree_pos
    have := P.1.isLt
    omega⟩ else 0

theorem boundedDivisorDegree_singleBoundedDivisor {n : ℕ}
    (P : AllowedPlace F K n) (hP : P.degree = 1) :
    boundedDivisorDegree F K (singleBoundedDivisor F K P) = 1 := by
  classical
  unfold boundedDivisorDegree singleBoundedDivisor
  rw [Finset.sum_eq_single P]
  · simp [hP]
  · intro A _ hAP
    simp [hAP]
  · intro hPmem
    exact (hPmem (Finset.mem_univ P)).elim

/-- 总次数为一时，恰有一个位置的重数为一，其余位置全为零。 -/
theorem degreeOne_unique_place {D : BoundedEffectiveDivisor F K 1}
    (hD : boundedDivisorDegree F K D = 1) :
    ∃ P : AllowedPlace F K 1, P.degree = 1 ∧ (D P).val = 1 ∧
      ∀ A, A ≠ P → (D A).val = 0 := by
  classical
  have hex : ∃ P, (D P).val ≠ 0 := by
    by_contra h
    push Not at h
    have hsum : boundedDivisorDegree F K D = 0 := by
      simp [boundedDivisorDegree, h]
    omega
  obtain ⟨P, hPne⟩ := hex
  have hterm_le (A : AllowedPlace F K 1) (hA : (D A).val ≠ 0) :
      (D A).val * A.degree ≤ 1 := by
    have hle := Finset.single_le_sum
      (f := fun A => (D A).val * A.degree) (s := Finset.univ)
      (fun A _ => Nat.zero_le _) (Finset.mem_univ A)
    unfold boundedDivisorDegree at hD
    omega
  have hPpos : 0 < P.degree := P.degree_pos
  have hPterm : (D P).val * P.degree = 1 := by
    apply le_antisymm (hterm_le P hPne)
    exact Nat.one_le_iff_ne_zero.mpr
      (mul_ne_zero hPne (Nat.ne_of_gt hPpos))
  have hPval : (D P).val = 1 := by
    have := Nat.le_mul_of_pos_right (D P).val hPpos
    omega
  have hPdeg : P.degree = 1 := by simpa [hPval] using hPterm
  have hsum_erase : ∑ A ∈ Finset.univ.erase P, (D A).val * A.degree = 0 := by
    have hadd := Finset.add_sum_erase Finset.univ
      (fun A => (D A).val * A.degree) (Finset.mem_univ P)
    unfold boundedDivisorDegree at hD
    omega
  have hzero (A : AllowedPlace F K 1) (hAP : A ≠ P) : (D A).val = 0 := by
    by_contra hA
    have hmem : A ∈ Finset.univ.erase P :=
      Finset.mem_erase.mpr ⟨hAP, Finset.mem_univ A⟩
    have hpos : 0 < (D A).val * A.degree :=
      Nat.mul_pos (Nat.pos_of_ne_zero hA) A.degree_pos
    have hle := Finset.single_le_sum
      (f := fun B => (D B).val * B.degree) (s := Finset.univ.erase P)
      (fun B _ => Nat.zero_le _) hmem
    omega
  exact ⟨P, hPdeg, hPval, hzero⟩

/-- 一次有效除子由唯一一个次数为一的位置及其重数一确定。 -/
noncomputable def effectiveDivisorsOfDegreeOneEquiv :
    EffectiveDivisorsOfDegree F K 1 ≃
      ↥(placesOfDegree F K 1) ⊕ ↥(infinityZeroPlacesOfDegree F K 1) := by
  classical
  let e := allowedPlaceDegreeEquiv F K (Nat.le_refl 1)
  refine
    { toFun := fun D =>
        e ⟨Classical.choose (degreeOne_unique_place F K D.2),
          (Classical.choose_spec (degreeOne_unique_place F K D.2)).1⟩
      invFun := fun Q =>
        let P := (e.symm Q).1
        ⟨singleBoundedDivisor F K P,
          boundedDivisorDegree_singleBoundedDivisor F K P (e.symm Q).2⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro D
    let P := Classical.choose (degreeOne_unique_place F K D.2)
    obtain ⟨hPdeg, hPval, hPzero⟩ :=
      Classical.choose_spec (degreeOne_unique_place F K D.2)
    dsimp only
    rw [e.symm_apply_apply]
    change (⟨singleBoundedDivisor F K P, _⟩ : EffectiveDivisorsOfDegree F K 1) = D
    apply Subtype.ext
    funext A
    apply Fin.ext
    by_cases hAP : A = P
    · subst A
      simpa [singleBoundedDivisor] using (show (D.1 P).val = 1 from hPval).symm
    · simp [singleBoundedDivisor, hAP, hPzero A hAP]
  · intro Q
    let P0 : {P : AllowedPlace F K 1 // P.degree = 1} := e.symm Q
    let P : AllowedPlace F K 1 := P0.1
    have hDP : (singleBoundedDivisor F K P P).val = 1 := by
      simp [singleBoundedDivisor]
    let P' := Classical.choose (degreeOne_unique_place F K
        (boundedDivisorDegree_singleBoundedDivisor F K P P0.2))
    obtain ⟨hP'deg, hP'val, hP'zero⟩ :=
      Classical.choose_spec (degreeOne_unique_place F K
        (boundedDivisorDegree_singleBoundedDivisor F K P P0.2))
    have hP'P : P' = P := by
      by_contra hne
      have hzero := hP'zero P (Ne.symm hne)
      rw [hDP] at hzero
      exact one_ne_zero hzero
    refine (congrArg e (Subtype.ext hP'P : (⟨P', hP'deg⟩ : {A : AllowedPlace F K 1 //
      A.degree = 1}) = e.symm Q)).trans (e.apply_symm_apply Q)

/-- 一次有效除子数等于一次闭点数。 -/
theorem card_effectiveDivisorsOfDegree_one :
    Fintype.card (EffectiveDivisorsOfDegree F K 1) = placeCount F K 1 := by
  rw [Fintype.card_congr (effectiveDivisorsOfDegreeOneEquiv F K), Fintype.card_sum]
  rfl

end GeneralFunctionField
end FormalDerivativeRiemann
