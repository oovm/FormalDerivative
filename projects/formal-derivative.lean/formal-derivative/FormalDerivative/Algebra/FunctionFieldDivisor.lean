import FormalDerivative.Algebra.FunctionFieldOrder
import FormalDerivative.Algebra.FunctionFieldProductFormula

/-!
# 真实除子与逐点极值除子

Mason–Stothers 的除子计数需要三样东西：

1. **除子系数等于位置阶**：对任意 `x ∈ Kˣ`，有限图与无穷远图的除子在每个位置处的
   系数都等于该位置处的阶。本文件用 `x = r / s`（整数环元素之比）把两个定义接起来。
2. **真实除子**：有限图的全部位置，加上无穷远图中 `(y)` 之上的位置（即 `X = ∞` 处）。
   两者无交并给出 `K` 的全部位置；由乘积公式，真实除子的次数为零。
3. **逐点极值除子**：三个除子的逐点 `min`、`max` 与离散度 `max − min`，以及配平恒等式
   `max + min = D + E + G`。这是把逐位置局部不等式累加成整体不等式的代数骨架：
   `Σ (max + min) = deg (div a + div b + div c) − Σ min`。

## 关于真实除子

`FunctionFieldComplete.fullPrincipalDivisorFinsupp` 把两个图表整个并起来，
`X = 0` 与 `X = ∞` 之外的每个位置被两个图表各数一次，因此它的次数不是零。
这里的 `trueDivisorFinsupp` 只取无穷远图在 `(y)` 之上的分量，使每个位置恰好出现一次，
并满足 `trueDivisorDegree x = principalDivisorDegree x + infinityPartDegree x = 0`。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors
open Polynomial FunctionField

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

noncomputable section

set_option maxHeartbeats 4000000

/-! ## 有限位置：除子系数等于阶 -/

/-- 分式域元素的有限除子系数等于该位置的阶。 -/
theorem principalDivisor_eq_placeOrder (P : FinitePlace F K) {x : K} (hx : x ≠ 0) :
    principalDivisor F K x P = placeOrder F K P x := by
  obtain ⟨r, s, hs, hrs⟩ := IsFractionRing.div_surjective (A := ringOfIntegers F K) x
  have hr : r ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_div] at hrs
    exact hx hrs.symm
  have hrK : algebraMap (ringOfIntegers F K) K r ≠ 0 := (IsFractionRing.injective _ _).ne hr
  have hs0 : s ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hs
  have hsK : algebraMap (ringOfIntegers F K) K s ≠ 0 := (IsFractionRing.injective _ _).ne hs0
  have hsinv : (algebraMap (ringOfIntegers F K) K s)⁻¹ ≠ 0 := inv_ne_zero hsK
  have hrs' : x = algebraMap (ringOfIntegers F K) K r *
      (algebraMap (ringOfIntegers F K) K s)⁻¹ := by
    rw [← hrs]
    ring
  have h1 : principalDivisor F K x P =
      principalDivisor F K (algebraMap (ringOfIntegers F K) K r) P -
        principalDivisor F K (algebraMap (ringOfIntegers F K) K s) P := by
    rw [hrs', principalDivisor_mul F K hrK hsinv, principalDivisor_inv]
    simp [sub_eq_add_neg]
  have h2 : placeOrder F K P x =
      placeOrder F K P (algebraMap (ringOfIntegers F K) K r) -
        placeOrder F K P (algebraMap (ringOfIntegers F K) K s) := by
    rw [hrs', placeOrder_mul F K P hrK hsinv, placeOrder_inv]
    ring
  rw [h1, h2, principalDivisor_algebraMap_eq_placeOrder F K P hr,
    principalDivisor_algebraMap_eq_placeOrder F K P hs0]

/-- 分式域元素的无穷远除子系数等于该无穷远位置的阶。 -/
theorem infinityPrincipalDivisor_eq_infinityOrder (P : InfinityPlace F K) {x : K}
    (hx : x ≠ 0) :
    infinityPrincipalDivisor F K x P = infinityOrder F K P x := by
  obtain ⟨r, s, hs, hrs⟩ := IsFractionRing.div_surjective (A := InfinityIntegers F K) x
  have hr : r ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_div] at hrs
    exact hx hrs.symm
  have hrK : algebraMap (InfinityIntegers F K) K r ≠ 0 := (IsFractionRing.injective _ _).ne hr
  have hs0 : s ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hs
  have hsK : algebraMap (InfinityIntegers F K) K s ≠ 0 := (IsFractionRing.injective _ _).ne hs0
  have hsinv : (algebraMap (InfinityIntegers F K) K s)⁻¹ ≠ 0 := inv_ne_zero hsK
  have hrs' : x = algebraMap (InfinityIntegers F K) K r *
      (algebraMap (InfinityIntegers F K) K s)⁻¹ := by
    rw [← hrs]
    ring
  have h1 : infinityPrincipalDivisor F K x P =
      infinityPrincipalDivisor F K (algebraMap (InfinityIntegers F K) K r) P -
        infinityPrincipalDivisor F K (algebraMap (InfinityIntegers F K) K s) P := by
    rw [hrs', infinityPrincipalDivisor_mul F K hrK hsinv, infinityPrincipalDivisor_inv]
    simp [sub_eq_add_neg]
  have h2 : infinityOrder F K P x =
      infinityOrder F K P (algebraMap (InfinityIntegers F K) K r) -
        infinityOrder F K P (algebraMap (InfinityIntegers F K) K s) := by
    rw [hrs', infinityOrder_mul F K P hrK hsinv, infinityOrder_inv]
    ring
  rw [h1, h2, infinityPrincipalDivisor_algebraMap_eq_infinityOrder F K P hr,
    infinityPrincipalDivisor_algebraMap_eq_infinityOrder F K P hs0]

/-! ## 真实除子 -/

/-- 真实除子：有限图的全部位置与无穷远图 `(y)` 之上的位置的无交并。 -/
noncomputable def trueDivisorFinsupp (x : K) : Place F K →₀ ℤ :=
  (principalDivisorFinsupp F K x).embDomain Function.Embedding.inl +
    (infinityPartFinsupp F K x).embDomain Function.Embedding.inr

@[simp]
theorem trueDivisorFinsupp_inl (x : K) (P : FinitePlace F K) :
    trueDivisorFinsupp F K x (Sum.inl P) = principalDivisor F K x P := by
  simp [trueDivisorFinsupp]

@[simp]
theorem trueDivisorFinsupp_inr (x : K) (P : InfinityPlace F K) :
    trueDivisorFinsupp F K x (Sum.inr P) = infinityPartFinsupp F K x P := by
  simp [trueDivisorFinsupp]

/-- 真实除子的次数。 -/
noncomputable def trueDivisorDegree (x : K) : ℤ :=
  fullDivisorDegree F K (trueDivisorFinsupp F K x)

/-- 真实除子的次数分解为有限部分与无穷远部分。 -/
theorem trueDivisorDegree_eq (x : K) :
    trueDivisorDegree F K x =
      principalDivisorDegree F K x + infinityPartDegree F K x := by
  rw [trueDivisorDegree, trueDivisorFinsupp, fullDivisorDegree, Finsupp.sum_add_index']
  · rw [Finsupp.sum_embDomain, Finsupp.sum_embDomain]
    rfl
  · intro P; simp
  · intro P a b; ring

/-- **乘积公式**：真实除子的次数为零。 -/
theorem trueDivisorDegree_eq_zero {x : K} (hx : x ≠ 0) : trueDivisorDegree F K x = 0 := by
  rw [trueDivisorDegree_eq]
  exact productFormula F K hx

/-- 真实除子对乘法可加。 -/
theorem trueDivisorFinsupp_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    trueDivisorFinsupp F K (x * y) =
      trueDivisorFinsupp F K x + trueDivisorFinsupp F K y := by
  apply Finsupp.ext
  intro P
  rcases P with P | P
  · rw [trueDivisorFinsupp_inl, Finsupp.add_apply, trueDivisorFinsupp_inl,
      trueDivisorFinsupp_inl, principalDivisor_mul F K hx hy]
    rfl
  · rw [trueDivisorFinsupp_inr, Finsupp.add_apply, trueDivisorFinsupp_inr,
      trueDivisorFinsupp_inr, infinityPartFinsupp_mul F K hx hy]
    rfl

/-- 真实除子次数对乘法可加。 -/
theorem trueDivisorDegree_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    trueDivisorDegree F K (x * y) =
      trueDivisorDegree F K x + trueDivisorDegree F K y := by
  rw [trueDivisorDegree, trueDivisorFinsupp_mul F K hx hy, fullDivisorDegree_add]
  rfl

/-! ## 逐点极值除子 -/

/-- 三个整数的配平恒等式。

若 `min x y ≤ z` 且中间值就是 `min x y`（即 `x = y` 或 `z = min x y`），则
`max + 2·min = x + y + z`。加法关系 `a + b = c` 下这两个前提逐位置成立：
超度量不等式给出 `min ≤ z`，`placeOrderFull_eq_min_of_ne` 给出无抵消时 `z = min`。 -/
theorem max_add_two_mul_min_three {x y z : ℤ} (hz : min x y ≤ z)
    (hmid : x = y ∨ z = min x y) :
    max x (max y z) + 2 * min x (min y z) = x + y + z := by
  rcases hmid with rfl | hzmin
  · have hxz : x ≤ z := by simpa using hz
    rw [← max_assoc, max_self, ← min_assoc, min_self]
    rcases le_total x z with h | h
    · rw [max_eq_right h, min_eq_left h]; ring
    · rw [max_eq_left h, min_eq_right h]; linarith
  · rw [hzmin]
    have hmax1 : max y (min x y) = y := max_eq_left (min_le_right x y)
    have hmin1 : min y (min x y) = min x y := min_eq_right (min_le_right x y)
    rw [hmax1, hmin1, ← min_assoc, min_self]
    have hxy : max x y + min x y = x + y := by
      rcases le_total x y with h | h
      · rw [max_eq_right h, min_eq_left h]; ring
      · rw [max_eq_left h, min_eq_right h]
    linarith

/-- 配平恒等式的加法形式：`max + (min + min) = x + y + z`。 -/
theorem max_add_min_add_min_three {x y z : ℤ} (hz : min x y ≤ z)
    (hmid : x = y ∨ z = min x y) :
    max x (max y z) + (min x (min y z) + min x (min y z)) = x + y + z := by
  have h := max_add_two_mul_min_three hz hmid
  linarith

/-- 三个除子的逐点最小值。 -/
noncomputable def divisorMin (D E G : Place F K →₀ ℤ) : Place F K →₀ ℤ :=
  Finsupp.ofSupportFinite (fun P => min (D P) (min (E P) (G P)))
    (by
      refine Set.Finite.subset
        (D.support.finite_toSet.union
          (E.support.finite_toSet.union G.support.finite_toSet)) ?_
      intro P hP
      have hP' : min (D P) (min (E P) (G P)) ≠ 0 := hP
      simp only [Finset.mem_coe, Set.mem_union, Finsupp.mem_support_iff]
      rcases min_choice (D P) (min (E P) (G P)) with h | h
      · exact Or.inl (h ▸ hP')
      · rcases min_choice (E P) (G P) with h' | h'
        · exact Or.inr (Or.inl (h.trans h' ▸ hP'))
        · exact Or.inr (Or.inr (h.trans h' ▸ hP')))

@[simp]
theorem divisorMin_apply (D E G : Place F K →₀ ℤ) (P : Place F K) :
    divisorMin F K D E G P = min (D P) (min (E P) (G P)) :=
  congrFun Finsupp.ofSupportFinite_coe P

/-- 三个除子的逐点最大值。 -/
noncomputable def divisorMax (D E G : Place F K →₀ ℤ) : Place F K →₀ ℤ :=
  Finsupp.ofSupportFinite (fun P => max (D P) (max (E P) (G P)))
    (by
      refine Set.Finite.subset
        (D.support.finite_toSet.union
          (E.support.finite_toSet.union G.support.finite_toSet)) ?_
      intro P hP
      have hP' : max (D P) (max (E P) (G P)) ≠ 0 := hP
      simp only [Finset.mem_coe, Set.mem_union, Finsupp.mem_support_iff]
      rcases max_choice (D P) (max (E P) (G P)) with h | h
      · exact Or.inl (h ▸ hP')
      · rcases max_choice (E P) (G P) with h' | h'
        · exact Or.inr (Or.inl (h.trans h' ▸ hP'))
        · exact Or.inr (Or.inr (h.trans h' ▸ hP')))

@[simp]
theorem divisorMax_apply (D E G : Place F K →₀ ℤ) (P : Place F K) :
    divisorMax F K D E G P = max (D P) (max (E P) (G P)) :=
  congrFun Finsupp.ofSupportFinite_coe P

/-- 有限图除子作为完整位置集上的除子（无穷远分量取零）。 -/
noncomputable def finiteChartDivisor (x : K) : Place F K →₀ ℤ :=
  (principalDivisorFinsupp F K x).embDomain Function.Embedding.inl

@[simp]
theorem finiteChartDivisor_inl (x : K) (P : FinitePlace F K) :
    finiteChartDivisor F K x (Sum.inl P) = principalDivisor F K x P :=
  Finsupp.embDomain_apply_self Function.Embedding.inl (principalDivisorFinsupp F K x) P

@[simp]
theorem finiteChartDivisor_inr (x : K) (P : InfinityPlace F K) :
    finiteChartDivisor F K x (Sum.inr P) = 0 := by
  refine Finsupp.embDomain_of_notMem_range Function.Embedding.inl _ _ ?_
  rintro ⟨Q, hQ⟩
  cases hQ

/-- **加法关系下的配平恒等式**：有限图上 `max + 2·min = a + b + c`。

这是把逐位置局部不等式累加成整体不等式的代数骨架：取次数后，右端是
`deg div (abc) = 0`，于是 `maxDeg + 2·minDeg = 0`。 -/
theorem finiteChart_max_add_min_add_min {a b c : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a + b = c) (hc : c ≠ 0) :
    divisorMax F K (finiteChartDivisor F K a) (finiteChartDivisor F K b)
        (finiteChartDivisor F K c) +
      (divisorMin F K (finiteChartDivisor F K a) (finiteChartDivisor F K b)
          (finiteChartDivisor F K c) +
        divisorMin F K (finiteChartDivisor F K a) (finiteChartDivisor F K b)
          (finiteChartDivisor F K c)) =
      finiteChartDivisor F K a + finiteChartDivisor F K b +
        finiteChartDivisor F K c := by
  apply Finsupp.ext
  intro P
  rcases P with P | P
  · simp only [Finsupp.add_apply, divisorMax_apply, divisorMin_apply,
      finiteChartDivisor_inl, principalDivisor_eq_placeOrder F K P ha,
      principalDivisor_eq_placeOrder F K P hb, principalDivisor_eq_placeOrder F K P hc]
    refine max_add_min_add_min_three ?_ ?_
    · have hstep := placeOrder_add_ge_min F K P (x := a) (y := b) (by rw [h]; exact hc)
      rwa [h] at hstep
    · by_cases hab : placeOrder F K P a = placeOrder F K P b
      · exact Or.inl hab
      · exact Or.inr (by
          have hfull := placeOrderFull_eq_min_of_ne F K ha hb h hc (Sum.inl P)
            (by simpa using hab)
          simpa using hfull)
  · simp only [Finsupp.add_apply, divisorMax_apply, divisorMin_apply, finiteChartDivisor_inr]
    simp

/-- **完整位置集上的配平恒等式**：`max + min + min = div a + div b + div c`。

有限位置用有限图的阶；`(y)` 之上的无穷远位置用无穷远处的阶；其余无穷远位置
（即 `X ≠ ∞` 的点）三个系数同时为零，逐点恒等式两端都为零。 -/
theorem trueDivisor_max_add_min_add_min {a b c : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a + b = c) (hc : c ≠ 0) :
    divisorMax F K (trueDivisorFinsupp F K a) (trueDivisorFinsupp F K b)
        (trueDivisorFinsupp F K c) +
      (divisorMin F K (trueDivisorFinsupp F K a) (trueDivisorFinsupp F K b)
          (trueDivisorFinsupp F K c) +
        divisorMin F K (trueDivisorFinsupp F K a) (trueDivisorFinsupp F K b)
          (trueDivisorFinsupp F K c)) =
      trueDivisorFinsupp F K a + trueDivisorFinsupp F K b +
        trueDivisorFinsupp F K c := by
  apply Finsupp.ext
  intro P
  rcases P with P | P
  · simp only [Finsupp.add_apply, divisorMax_apply, divisorMin_apply,
      trueDivisorFinsupp_inl, principalDivisor_eq_placeOrder F K P ha,
      principalDivisor_eq_placeOrder F K P hb, principalDivisor_eq_placeOrder F K P hc]
    refine max_add_min_add_min_three ?_ ?_
    · have hstep := placeOrder_add_ge_min F K P (x := a) (y := b) (by rw [h]; exact hc)
      rwa [h] at hstep
    · by_cases hab : placeOrder F K P a = placeOrder F K P b
      · exact Or.inl hab
      · exact Or.inr (by
          have hfull := placeOrderFull_eq_min_of_ne F K ha hb h hc (Sum.inl P)
            (by simpa using hab)
          simpa using hfull)
  · simp only [Finsupp.add_apply, divisorMax_apply, divisorMin_apply,
      trueDivisorFinsupp_inr, infinityPartFinsupp_apply]
    by_cases hmem : P.asIdeal ∈
        (Ideal.span {infinityChartX F K}).primesOver (InfinityIntegers F K)
    · simp only [if_pos hmem, infinityPrincipalDivisor_eq_infinityOrder F K P ha,
        infinityPrincipalDivisor_eq_infinityOrder F K P hb,
        infinityPrincipalDivisor_eq_infinityOrder F K P hc]
      refine max_add_min_add_min_three ?_ ?_
      · have hstep := infinityOrder_add_ge_min F K P (x := a) (y := b) (by rw [h]; exact hc)
        rwa [h] at hstep
      · by_cases hab : infinityOrder F K P a = infinityOrder F K P b
        · exact Or.inl hab
        · exact Or.inr (by
            have hfull := placeOrderFull_eq_min_of_ne F K ha hb h hc (Sum.inr P)
              (by simpa using hab)
            simpa using hfull)
    · simp only [if_neg hmem]
      norm_num

/-! ## 次数层面的配平恒等式 -/

/-- 三个主除子的逐点最大次数。 -/
noncomputable def maxOrderDegree (a b c : K) : ℤ :=
  fullDivisorDegree F K (divisorMax F K (trueDivisorFinsupp F K a)
    (trueDivisorFinsupp F K b) (trueDivisorFinsupp F K c))

/-- 三个主除子的逐点最小次数（Mason 不等式左端的负数）。 -/
noncomputable def minOrderDegree (a b c : K) : ℤ :=
  fullDivisorDegree F K (divisorMin F K (trueDivisorFinsupp F K a)
    (trueDivisorFinsupp F K b) (trueDivisorFinsupp F K c))

/-- **次数层面的配平**：`maxDeg + 2·minDeg = 0`。

三个主除子之和的次数为零（乘积公式），逐点配平恒等式取次数后即得。 -/
theorem maxOrderDegree_add_two_mul_minOrderDegree {a b c : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a + b = c) (hc : c ≠ 0) :
    maxOrderDegree F K a b c + 2 * minOrderDegree F K a b c = 0 := by
  have hdeg := congrArg (fullDivisorDegree F K)
    (trueDivisor_max_add_min_add_min F K ha hb h hc)
  simp only [fullDivisorDegree_add] at hdeg
  have h1 : fullDivisorDegree F K (trueDivisorFinsupp F K a) = 0 :=
    trueDivisorDegree_eq_zero F K ha
  have h2 : fullDivisorDegree F K (trueDivisorFinsupp F K b) = 0 :=
    trueDivisorDegree_eq_zero F K hb
  have h3 : fullDivisorDegree F K (trueDivisorFinsupp F K c) = 0 :=
    trueDivisorDegree_eq_zero F K hc
  rw [h1, h2, h3] at hdeg
  unfold maxOrderDegree minOrderDegree
  linarith

/-- 离散度除子：`max − min`，在“三值不全相等”的位置处非零。 -/
noncomputable def divisorSpread (D E G : Place F K →₀ ℤ) : Place F K →₀ ℤ :=
  divisorMax F K D E G - divisorMin F K D E G

@[simp]
theorem divisorSpread_apply (D E G : Place F K →₀ ℤ) (P : Place F K) :
    divisorSpread F K D E G P =
      max (D P) (max (E P) (G P)) - min (D P) (min (E P) (G P)) := by
  rw [divisorSpread, Finsupp.sub_apply, divisorMax_apply, divisorMin_apply]

/-- 离散度逐点非负。 -/
theorem divisorSpread_nonneg (D E G : Place F K →₀ ℤ) (P : Place F K) :
    0 ≤ divisorSpread F K D E G P := by
  rw [divisorSpread_apply, sub_nonneg]
  exact le_trans (min_le_left _ _) (le_max_left _ _)

/-- 离散度为零当且仅当三个除子在该位置的系数全相等。 -/
theorem divisorSpread_eq_zero_iff (D E G : Place F K →₀ ℤ) (P : Place F K) :
    divisorSpread F K D E G P = 0 ↔ D P = E P ∧ E P = G P := by
  rw [divisorSpread_apply, sub_eq_zero]
  constructor
  · intro hmaxmin
    have hD : D P = max (D P) (max (E P) (G P)) := by
      refine le_antisymm (le_max_left _ _) ?_
      rw [hmaxmin]
      exact min_le_left _ _
    have hE : E P = max (D P) (max (E P) (G P)) := by
      refine le_antisymm (le_trans (le_max_left _ _) (le_max_right _ _)) ?_
      rw [hmaxmin]
      exact le_trans (min_le_right _ _) (min_le_left _ _)
    have hG : G P = max (D P) (max (E P) (G P)) := by
      refine le_antisymm (le_trans (le_max_right _ _) (le_max_right _ _)) ?_
      rw [hmaxmin]
      exact le_trans (min_le_right _ _) (min_le_right _ _)
    exact ⟨hD.trans hE.symm, hE.trans hG.symm⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    simp

/-! ## 离散度的次数 -/

/-- 三个主除子的离散度次数：Mason 右端修正项 `#S` 的加权计数。 -/
noncomputable def spreadDegree (a b c : K) : ℤ :=
  fullDivisorDegree F K (divisorSpread F K (trueDivisorFinsupp F K a)
    (trueDivisorFinsupp F K b) (trueDivisorFinsupp F K c))

/-- 离散度次数非负。 -/
theorem spreadDegree_nonneg (a b c : K) : 0 ≤ spreadDegree F K a b c := by
  rw [spreadDegree, fullDivisorDegree]
  refine Finsupp.sum_nonneg ?_
  intro P n
  exact mul_nonneg (divisorSpread_nonneg F K _ _ _ P) (by positivity)

/-- 离散度次数把最小值次数补成最大值次数：`minDeg + spreadDeg = maxDeg`。 -/
theorem minOrderDegree_add_spreadDegree (a b c : K) :
    minOrderDegree F K a b c + spreadDegree F K a b c = maxOrderDegree F K a b c := by
  rw [minOrderDegree, spreadDegree, maxOrderDegree, divisorSpread, ← fullDivisorDegree_add]
  congr 1
  abel

/-- 与配平恒等式合并：`3·minDeg + spreadDeg = 0`。 -/
theorem three_mul_minOrderDegree_add_spreadDegree {a b c : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a + b = c) (hc : c ≠ 0) :
    3 * minOrderDegree F K a b c + spreadDegree F K a b c = 0 := by
  have hbal := maxOrderDegree_add_two_mul_minOrderDegree F K ha hb h hc
  have hsplit := minOrderDegree_add_spreadDegree F K a b c
  linarith

end

end FormalDerivative
