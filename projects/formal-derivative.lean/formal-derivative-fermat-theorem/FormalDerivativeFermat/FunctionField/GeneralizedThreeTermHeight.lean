import FormalDerivativeFermat.FunctionField.PowerSumHeight

/-!
# 一般三 term Mason 高度预算与广义幂方程

对 `a+b=c`，若三值在每个位置的最小阶都不大于零（本原/无公共零点条件），
则任一坐标 `x∈{a,b,c}` 的负极部次数不超过 `-minOrderDegree a b c`。
于是同一条 Mason 不等式同时给出

`poleDegree x ≤ R + 2g_a - 2`，

其中 `R=spreadSupportDegree a b c`。对 `a=X^l,b=Y^m,c=Z^n`，
在 `X,Y,Z` 无公共正阶且其真实除子支撑含于 `S` 时，得到三个不等式

`l*poleDegree X ≤ sDegree S + 2g_a-2` 等。

该结论是必要高度条件，不声称任意函数域坐标为常数，也不把 `S` 的加权次数
等同于点的个数。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors
open Polynomial FunctionField

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

noncomputable section

set_option maxHeartbeats 2000000

/-! ## 最小阶与任一坐标的负极部 -/

/-- 若三个整数的最小值非正，则任一项的负极部不超过该最小值的相反数。 -/
theorem negPart_le_neg_min_three (a b c : ℤ) (hmin : min a (min b c) ≤ 0) :
    max 0 (-a) ≤ -min a (min b c) := by
  by_cases ha : 0 ≤ a
  · rw [max_eq_left (by linarith)]
    linarith
  · have ha' : a < 0 := by linarith
    have hle : min a (min b c) ≤ a := min_le_left _ _
    rw [max_eq_right (by linarith)]
    linarith

/-- 三元最小值在交换前两项时不变。 -/
theorem min_three_swap_left (a b c : ℤ) :
    min b (min a c) = min a (min b c) := by
  rw [← min_assoc, ← min_assoc, min_comm b a]

/-- 三元最小值在把第三项换到首位时不变。 -/
theorem min_three_rotate (a b c : ℤ) :
    min c (min a b) = min a (min b c) := by
  rw [← min_assoc, min_comm c a, min_assoc, min_comm c b]

/-- 一般三值离散度支撑含于有限集时的加权次数上界。 -/
theorem spreadSupportDegree3_le_sDegree_of_support_subset
    (a b c : K) {S : Finset (Place F K)}
    (hS : (divisorSpread F K (trueDivisorFinsupp F K a)
      (trueDivisorFinsupp F K b) (trueDivisorFinsupp F K c)).support ⊆ S) :
    spreadSupportDegree F K a b c ≤ sDegree F K S := by
  rw [spreadSupportDegree, supportDegree, sDegree]
  exact Finset.sum_le_sum_of_subset_of_nonneg hS
    (fun P _ _ => Int.natCast_nonneg _)

/-- 三个真实除子的支撑均含于 S 时，离散度支撑也含于 S。 -/
theorem divisorSpread3_support_subset_of_supports_subset
    (a b c : K) {S : Finset (Place F K)}
    (haS : (trueDivisorFinsupp F K a).support ⊆ S)
    (hbS : (trueDivisorFinsupp F K b).support ⊆ S)
    (hcS : (trueDivisorFinsupp F K c).support ⊆ S) :
    (divisorSpread F K (trueDivisorFinsupp F K a)
      (trueDivisorFinsupp F K b) (trueDivisorFinsupp F K c)).support ⊆ S := by
  intro P hP
  by_contra hPS
  have ha0 : trueDivisorFinsupp F K a P = 0 := by
    by_contra h
    exact hPS (haS (Finsupp.mem_support_iff.mpr h))
  have hb0 : trueDivisorFinsupp F K b P = 0 := by
    by_contra h
    exact hPS (hbS (Finsupp.mem_support_iff.mpr h))
  have hc0 : trueDivisorFinsupp F K c P = 0 := by
    by_contra h
    exact hPS (hcS (Finsupp.mem_support_iff.mpr h))
  have hzero : divisorSpread F K (trueDivisorFinsupp F K a)
      (trueDivisorFinsupp F K b) (trueDivisorFinsupp F K c) P = 0 := by
    rw [divisorSpread_apply, ha0, hb0, hc0]
    simp
  exact (Finsupp.mem_support_iff.mp hP) hzero

/-- **一般三坐标高度界**：同一条 Mason 不等式控制三个坐标的极点次数。 -/
theorem abc_triple_pole_bounds
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    {a b c : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a + b = c) {W : K}
    (hWform : W = c * D a - a * D c) (hW : W ≠ 0)
    (hprimitive : ∀ P, divisorMin F K (trueDivisorFinsupp F K a)
      (trueDivisorFinsupp F K b) (trueDivisorFinsupp F K c) P ≤ 0)
    {S : Finset (Place F K)}
    (hS : (divisorSpread F K (trueDivisorFinsupp F K a)
      (trueDivisorFinsupp F K b) (trueDivisorFinsupp F K c)).support ⊆ S) :
    poleDegree F K a ≤ sDegree F K S + 2 * twoChartArithmeticGenus F K - 2 ∧
      poleDegree F K b ≤ sDegree F K S + 2 * twoChartArithmeticGenus F K - 2 ∧
      poleDegree F K c ≤ sDegree F K S + 2 * twoChartArithmeticGenus F K - 2 := by
  have hmason := mason_classical_unconditional F K D hD hDmap
    ha hb hc hab hWform hW
  have hR := spreadSupportDegree3_le_sDegree_of_support_subset F K a b c hS
  have hda : fullDivisorDegree F K (divisorNegPart F K (trueDivisorFinsupp F K a)) ≤
      -minOrderDegree F K a b c := by
    have hpoint : ∀ P, divisorNegPart F K (trueDivisorFinsupp F K a) P ≤
        (-divisorMin F K (trueDivisorFinsupp F K a)
          (trueDivisorFinsupp F K b) (trueDivisorFinsupp F K c)) P := by
      intro P
      rw [divisorNegPart_apply, Finsupp.neg_apply, divisorMin_apply]
      exact negPart_le_neg_min_three _ _ _ (hprimitive P)
    have hdeg := fullDivisorDegree_le_of_apply_le F K hpoint
    rwa [fullDivisorDegree_neg] at hdeg
  have hdb : fullDivisorDegree F K (divisorNegPart F K (trueDivisorFinsupp F K b)) ≤
      -minOrderDegree F K a b c := by
    have hpoint : ∀ P, divisorNegPart F K (trueDivisorFinsupp F K b) P ≤
        (-divisorMin F K (trueDivisorFinsupp F K a)
          (trueDivisorFinsupp F K b) (trueDivisorFinsupp F K c)) P := by
      intro P
      rw [divisorNegPart_apply, Finsupp.neg_apply, divisorMin_apply]
      have hmin : min (trueDivisorFinsupp F K a P)
          (min (trueDivisorFinsupp F K b P) (trueDivisorFinsupp F K c P)) ≤ 0 :=
        hprimitive P
      rw [← min_three_swap_left]
      exact negPart_le_neg_min_three _ _ _ (min_three_swap_left _ _ _ ▸ hmin)
    have hdeg := fullDivisorDegree_le_of_apply_le F K hpoint
    rwa [fullDivisorDegree_neg] at hdeg
  have hdc : fullDivisorDegree F K (divisorNegPart F K (trueDivisorFinsupp F K c)) ≤
      -minOrderDegree F K a b c := by
    have hpoint : ∀ P, divisorNegPart F K (trueDivisorFinsupp F K c) P ≤
        (-divisorMin F K (trueDivisorFinsupp F K a)
          (trueDivisorFinsupp F K b) (trueDivisorFinsupp F K c)) P := by
      intro P
      rw [divisorNegPart_apply, Finsupp.neg_apply, divisorMin_apply]
      have hmin : min (trueDivisorFinsupp F K a P)
          (min (trueDivisorFinsupp F K b P) (trueDivisorFinsupp F K c P)) ≤ 0 :=
        hprimitive P
      have hmin' : min (trueDivisorFinsupp F K c P)
          (min (trueDivisorFinsupp F K a P) (trueDivisorFinsupp F K b P)) ≤ 0 := by
        rw [min_three_rotate]
        exact hmin
      have hle := negPart_le_neg_min_three (trueDivisorFinsupp F K c P)
        (trueDivisorFinsupp F K a P) (trueDivisorFinsupp F K b P) hmin'
      rw [min_three_rotate] at hle
      exact hle
    have hdeg := fullDivisorDegree_le_of_apply_le F K hpoint
    rwa [fullDivisorDegree_neg] at hdeg
  change poleDegree F K a ≤ -minOrderDegree F K a b c at hda
  change poleDegree F K b ≤ -minOrderDegree F K a b c at hdb
  change poleDegree F K c ≤ -minOrderDegree F K a b c at hdc
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- 正指数幂保持“无公共正阶”：若三个幂在某点均为正，则底数也均为正。 -/
theorem pow_divisorMin_nonpos_of_base
    {X Y Z : K} (hX : X ≠ 0) (hY : Y ≠ 0) (hZ : Z ≠ 0)
    {l m n : ℕ} (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hprimitive : ∀ P, divisorMin F K (trueDivisorFinsupp F K X)
      (trueDivisorFinsupp F K Y) (trueDivisorFinsupp F K Z) P ≤ 0) (P : Place F K) :
    divisorMin F K (trueDivisorFinsupp F K (X ^ l))
      (trueDivisorFinsupp F K (Y ^ m)) (trueDivisorFinsupp F K (Z ^ n)) P ≤ 0 := by
  by_contra h
  have hpos : 0 < min (trueDivisorFinsupp F K (X ^ l) P)
      (min (trueDivisorFinsupp F K (Y ^ m) P)
        (trueDivisorFinsupp F K (Z ^ n) P)) := by
    rw [divisorMin_apply] at h
    exact lt_of_not_ge h
  have hXp : 0 < trueDivisorFinsupp F K (X ^ l) P := by
    exact lt_of_lt_of_le hpos (min_le_left _ _)
  have hYp : 0 < trueDivisorFinsupp F K (Y ^ m) P := by
    exact lt_of_lt_of_le hpos (le_trans (min_le_right _ _) (min_le_left _ _))
  have hZp : 0 < trueDivisorFinsupp F K (Z ^ n) P := by
    exact lt_of_lt_of_le hpos (le_trans (min_le_right _ _) (min_le_right _ _))
  rw [trueDivisorFinsupp_pow_apply F K hX l P] at hXp
  rw [trueDivisorFinsupp_pow_apply F K hY m P] at hYp
  rw [trueDivisorFinsupp_pow_apply F K hZ n P] at hZp
  have hl' : (0 : ℤ) < l := by exact_mod_cast hl
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hX0 : 0 < trueDivisorFinsupp F K X P := by nlinarith
  have hY0 : 0 < trueDivisorFinsupp F K Y P := by nlinarith
  have hZ0 : 0 < trueDivisorFinsupp F K Z P := by nlinarith
  have hbase := hprimitive P
  rw [divisorMin_apply] at hbase
  have hminpos : 0 < min (trueDivisorFinsupp F K X P)
      (min (trueDivisorFinsupp F K Y P) (trueDivisorFinsupp F K Z P)) := by
    exact lt_min hX0 (lt_min hY0 hZ0)
  linarith

/-- **广义幂方程的三坐标高度界**。

`hprimitive` 排除 `X,Y,Z` 在同一位置全为正阶的公共零点；
`hXS,hYS,hZS` 给出支撑集。结论中的 `l,m,n` 不要求相等。 -/
theorem generalized_power_height_bounds
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    {X Y Z : K} (hX : X ≠ 0) (hY : Y ≠ 0) (hZ : Z ≠ 0)
    {l m n : ℕ} (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (h : X ^ l + Y ^ m = Z ^ n)
    (hW : Z ^ n * D (X ^ l) - X ^ l * D (Z ^ n) ≠ 0)
    (hprimitive : ∀ P, divisorMin F K (trueDivisorFinsupp F K X)
      (trueDivisorFinsupp F K Y) (trueDivisorFinsupp F K Z) P ≤ 0)
    {S : Finset (Place F K)}
    (hXS : (trueDivisorFinsupp F K X).support ⊆ S)
    (hYS : (trueDivisorFinsupp F K Y).support ⊆ S)
    (hZS : (trueDivisorFinsupp F K Z).support ⊆ S) :
    (l : ℤ) * poleDegree F K X ≤
        sDegree F K S + 2 * twoChartArithmeticGenus F K - 2 ∧
      (m : ℤ) * poleDegree F K Y ≤
        sDegree F K S + 2 * twoChartArithmeticGenus F K - 2 ∧
      (n : ℤ) * poleDegree F K Z ≤
        sDegree F K S + 2 * twoChartArithmeticGenus F K - 2 := by
  have hA : X ^ l ≠ 0 := pow_ne_zero l hX
  have hB : Y ^ m ≠ 0 := pow_ne_zero m hY
  have hC : Z ^ n ≠ 0 := pow_ne_zero n hZ
  have hAS : (trueDivisorFinsupp F K (X ^ l)).support ⊆ S :=
    (trueDivisorFinsupp_pow_support_subset F K hX l).trans hXS
  have hBS : (trueDivisorFinsupp F K (Y ^ m)).support ⊆ S :=
    (trueDivisorFinsupp_pow_support_subset F K hY m).trans hYS
  have hCS : (trueDivisorFinsupp F K (Z ^ n)).support ⊆ S :=
    (trueDivisorFinsupp_pow_support_subset F K hZ n).trans hZS
  have hspread := divisorSpread3_support_subset_of_supports_subset F K
    (X ^ l) (Y ^ m) (Z ^ n) hAS hBS hCS
  have hmin := pow_divisorMin_nonpos_of_base F K hX hY hZ hl hm hn hprimitive
  have hbound := abc_triple_pole_bounds F K D hD hDmap hA hB hC h rfl hW hmin hspread
  rw [poleDegree_pow F K hX l, poleDegree_pow F K hY m,
    poleDegree_pow F K hZ n] at hbound
  exact hbound

#print axioms generalized_power_height_bounds
#print axioms abc_triple_pole_bounds

end

end FormalDerivative
