import FormalDerivativeRiemann.EffectiveDivisors
import FormalDerivativeRiemann.FunctionFieldZetaEulerClosedForm

/-!
# 从位置的对数导数到有效除子计数

在 n 次除子上标记一个素位幂 mP。每次标记只贡献 deg P；
先固定除子求和得到 n，先固定 mP 则通过减去 mP 得到全部余除子。
-/

namespace FormalDerivativeRiemann.GeneralFunctionField

open FormalDerivative Finset
open scoped Polynomial RatFunc

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

variable (F K : Type*) [Field F] [Fintype F] [DecidableEq F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

/-- 移除固定位置上的 m 重，反向唯一加回；两个图中的零权重副本不参与。 -/
noncomputable def removePlacePowerEquiv {n m j : ℕ} (P : AllowedPlace F K n)
    (hm : m * P.degree = j) (hj : j ≤ n) :
    {D : TrueEffectiveDivisorsOfDegree F K n // (m : ℤ) ≤ D.1 P.place} ≃
      TrueEffectiveDivisorsOfDegree F K (n - j) := by
  classical
  let S : Place F K →₀ ℤ := Finsupp.single P.place (m : ℤ)
  have hs : S P.place = (m : ℤ) := Finsupp.single_eq_same
  have hz (Q : Place F K) (h : truePlaceDegree F K Q = 0) : S Q = 0 := by
    have hne : P.place ≠ Q := by
      intro e
      rw [← e, truePlaceDegree_AllowedPlace_place] at h
      have := P.degree_pos
      omega
    exact Finsupp.single_eq_of_ne hne.symm
  have hd : trueDegreeOf F K S = j := by
    unfold S
    rw [trueDegreeOf_single, truePlaceDegree_AllowedPlace_place]
    exact_mod_cast hm
  refine
    { toFun := fun D => ⟨D.1.1 - S, ⟨?_, ?_⟩, ?_⟩
      invFun := fun E => ⟨⟨E.1 + S, ⟨?_, ?_⟩, ?_⟩, ?_⟩
      left_inv := fun D => Subtype.ext (Subtype.ext (sub_add_cancel D.1.1 S))
      right_inv := fun E => Subtype.ext (add_sub_cancel_right E.1 S) }
  · intro Q
    rw [Finsupp.sub_apply, sub_nonneg]
    by_cases h : P.place = Q
    · rw [← h, hs]
      exact D.2
    · rw [show S Q = 0 from Finsupp.single_eq_of_ne (Ne.symm h)]
      exact D.1.2.1.1 Q
  · intro Q h
    rw [Finsupp.sub_apply, D.1.2.1.2 Q h, hz Q h, sub_zero]
  · have he := trueDegreeOf_add F K (D.1.1 - S) S
    rw [sub_add_cancel, D.1.2.2, hd] at he
    omega
  · intro Q
    rw [Finsupp.add_apply]
    refine add_nonneg (E.2.1.1 Q) ?_
    by_cases h : P.place = Q
    · rw [← h, hs]
      exact Int.natCast_nonneg _
    · rw [show S Q = 0 from Finsupp.single_eq_of_ne (Ne.symm h)]
  · intro Q h
    rw [Finsupp.add_apply, E.2.1.2 Q h, hz Q h, add_zero]
  · rw [trueDegreeOf_add, E.2.2, hd, Nat.cast_sub hj]
    ring
  · rw [Finsupp.add_apply, hs]
    exact le_add_of_nonneg_left (E.2.1.1 _)

/-- 重数 a 的素位所带的正幂，按总次数 j = i+1 分组。 -/
private theorem sum_marked_powers {d a n : ℕ} (hd : 0 < d) (ha : a * d ≤ n) :
    (∑ i ∈ range n, if d ∣ i+1 ∧ (i+1)/d ≤ a then d else 0) = a * d := by
  rw [← sum_filter]
  symm
  calc
    a * d = ∑ _i ∈ range a, d := by simp
    _ = _ := by
      refine sum_bij (fun k _ => (k + 1) * d - 1) ?_ ?_ ?_ (by intros; rfl)
      · intro k hk
        have hle := Nat.mul_le_mul_right d (show k+1 ≤ a from mem_range.mp hk)
        have hp := Nat.mul_pos (Nat.succ_pos k) hd
        rw [mem_filter, mem_range, Nat.sub_add_cancel hp, Nat.mul_div_cancel _ hd]
        have hpos : 0 < (k+1)*d := hp
        have hbound : (k+1)*d ≤ n := hle.trans ha
        exact ⟨by omega, dvd_mul_left _ _, mem_range.mp hk⟩
      · intro k _ l _ he
        have h1 := Nat.mul_pos (Nat.succ_pos k) hd
        have h2 := Nat.mul_pos (Nat.succ_pos l) hd
        have he' := congrArg (· + 1) he
        rw [Nat.sub_add_cancel h1, Nat.sub_add_cancel h2] at he'
        exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_right hd he')
      · intro i hi
        obtain ⟨_, hdvd, hle⟩ := mem_filter.mp hi
        have he := Nat.div_mul_cancel hdvd
        have hp : 0 < (i+1)/d := Nat.pos_of_ne_zero (by
          intro h
          rw [h, zero_mul] at he
          omega)
        refine ⟨(i+1)/d - 1, mem_range.mpr (by omega), ?_⟩
        rw [Nat.sub_add_cancel hp, he, Nat.add_sub_cancel]

private noncomputable def marked {n : ℕ} (D : TrueEffectiveDivisorsOfDegree F K n)
    (P : AllowedPlace F K n) (j : ℕ) : ℕ :=
  if P.degree ∣ j ∧ ((j / P.degree : ℕ) : ℤ) ≤ D.1 P.place then P.degree else 0

private theorem marked_sum_divisor {n : ℕ} (D : TrueEffectiveDivisorsOfDegree F K n) :
    (∑ P : AllowedPlace F K n, ∑ i ∈ range n, marked F K D P (i+1)) = n := by
  obtain ⟨E, rfl⟩ := (effectiveDivisorsEquiv F K n).surjective D
  refine Eq.trans ?_ E.2
  unfold boundedDivisorDegree
  apply sum_congr rfl
  intro P hp
  have hle : (E.1 P).val * P.degree ≤ n := by
    have h := single_le_sum (s := univ) (f := fun Q => (E.1 Q).val * Q.degree)
      (fun _ _ => Nat.zero_le _) hp
    exact h.trans (le_of_eq E.2)
  have hval : ((effectiveDivisorsEquiv F K n) E).1 P.place = ((E.1 P).val : ℤ) :=
    boundedDivisor_apply_AllowedPlace_place F K E.1 P
  simpa only [marked, hval, Int.ofNat_le] using sum_marked_powers P.degree_pos hle

private theorem marked_sum_place {n j : ℕ} (P : AllowedPlace F K n) (hj : j ≤ n) :
    (∑ D : TrueEffectiveDivisorsOfDegree F K n, marked F K D P j) =
      (if P.degree ∣ j then P.degree else 0) *
        Fintype.card (TrueEffectiveDivisorsOfDegree F K (n-j)) := by
  classical
  by_cases h : P.degree ∣ j
  · let m := j / P.degree
    let e := removePlacePowerEquiv F K P (Nat.div_mul_cancel h) hj
    have hc := Fintype.card_congr e
    rw [Fintype.card_subtype] at hc
    simp only [marked, h, true_and, ↓reduceIte]
    rw [← sum_filter, sum_const, smul_eq_mul, hc, mul_comm]
  · simp [marked, h]

/-- 对固定 j，将所有可能贡献的素位按其真实次数 d | j 汇总。 -/
theorem allowedPlace_sum_degree_dvd {n j : ℕ} (hj : 0 < j) (hjn : j ≤ n) :
    (∑ P : AllowedPlace F K n, if P.degree ∣ j then P.degree else 0) =
      ∑ d ∈ j.divisors, d * placeCount F K d := by
  classical
  rw [← sum_filter]
  rw [← sum_fiberwise_of_maps_to (g := AllowedPlace.degree F K) (t := j.divisors)
    (fun P hp => Nat.mem_divisors.mpr ⟨(mem_filter.mp hp).2, hj.ne'⟩)]
  apply sum_congr rfl
  intro d hd
  have hdiv := (Nat.mem_divisors.mp hd).1
  have hc := card_allowedPlaceDegree F K ((Nat.le_of_dvd hj hdiv).trans hjn)
  rw [Fintype.card_subtype] at hc
  have hfilter : (univ.filter fun P : AllowedPlace F K n => P.degree ∣ j ∧ P.degree = d) =
      (univ.filter fun P : AllowedPlace F K n => P.degree = d) := by
    ext P
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨And.right, fun h => ⟨h.symm ▸ hdiv, h⟩⟩
  rw [filter_filter, hfilter]
  calc
    _ = ∑ _P ∈ (univ.filter fun P : AllowedPlace F K n => P.degree = d), d :=
      sum_congr rfl fun _ hp => (mem_filter.mp hp).2
    _ = _ := by rw [sum_const, smul_eq_mul, hc, mul_comm]

/-- 每个标记按 deg P 计权。先固定 D，再固定 j 与 P，得到 Euler 卷积。 -/
theorem effectiveDivisor_count_recurrence (n : ℕ) :
    n * Fintype.card (TrueEffectiveDivisorsOfDegree F K n) =
      ∑ i ∈ range n, (∑ d ∈ (i+1).divisors, d * placeCount F K d) *
        Fintype.card (TrueEffectiveDivisorsOfDegree F K (n-(i+1))) := by
  classical
  calc
    _ = ∑ D : TrueEffectiveDivisorsOfDegree F K n,
          ∑ P : AllowedPlace F K n, ∑ i ∈ range n, marked F K D P (i+1) := by
      simp only [marked_sum_divisor, sum_const, card_univ, smul_eq_mul, mul_comm]
    _ = ∑ i ∈ range n, ∑ P : AllowedPlace F K n,
          ∑ D : TrueEffectiveDivisorsOfDegree F K n, marked F K D P (i+1) := by
      rw [sum_comm]
      conv_lhs =>
        arg 2
        ext P
        rw [sum_comm]
      rw [sum_comm]
    _ = _ := by
      refine sum_congr rfl fun i hi => ?_
      have hij : i+1 ≤ n := mem_range.mp hi
      simp_rw [marked_sum_place F K _ hij]
      rw [← sum_mul, allowedPlace_sum_degree_dvd F K (Nat.succ_pos i) hij]

/-- 位置 ζ 的形式导数递推唯一确定系数；它恰好计算无冗余真实有效除子。 -/
theorem coeff_placeZetaSer_eq_card_trueEffectiveDivisors (n : ℕ) :
    PowerSeries.coeff n (placeZetaSer F K) =
      (Fintype.card (TrueEffectiveDivisorsOfDegree F K n) : ℂ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_placeZetaSer,
        card_trueEffectiveDivisorsOfDegree, card_effectiveDivisorsOfDegree_zero, Nat.cast_one]
    | succ n =>
      apply mul_left_cancel₀ (show ((n + 1 : ℕ) : ℂ) ≠ 0 by exact_mod_cast Nat.succ_ne_zero n)
      rw [coeff_succ_placeZetaSer, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => eulerB F K (i+1) * PowerSeries.coeff j (placeZetaSer F K))]
      rw [← Nat.cast_mul, effectiveDivisor_count_recurrence, Nat.cast_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [ih (n-i) (by omega), Nat.succ_sub_succ_eq_sub, Nat.cast_mul, Nat.cast_sum]
      simp only [eulerB, Nat.cast_mul]

/-- 同一公式在 S106 的有界有限编码上成立。 -/
theorem coeff_placeZetaSer_eq_card_effectiveDivisors (n : ℕ) :
    PowerSeries.coeff n (placeZetaSer F K) =
      (Fintype.card (EffectiveDivisorsOfDegree F K n) : ℂ) := by
  rw [coeff_placeZetaSer_eq_card_trueEffectiveDivisors, card_trueEffectiveDivisorsOfDegree]

end FormalDerivativeRiemann.GeneralFunctionField
