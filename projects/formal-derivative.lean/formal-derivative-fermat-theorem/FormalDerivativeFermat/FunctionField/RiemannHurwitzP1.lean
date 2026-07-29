import FormalDerivativeFermat.FunctionField.LogDerivative
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.ComputeDegree

/-!
# `P¹` 上的精确 abc 缺陷公式

对 `f = p/q`（`p, q` 互素、`q - p ≠ 0`、`W = p'q - pq' ≠ 0`），三点纤维
`S = f⁻¹{0,1,∞}` 的点数满足精确公式

`|S| = deg f + 2 + Σ_{P ∉ S} (e_P - 1)`

（`deg f = max(deg p, deg q)`；右端的和是三个指定纤维以外的总分歧）。
本文件对两种次数关系都证明该式：

* `deg p ≠ deg q`：`∞` 是极点或零点，`|S| = deg f + 2 + defect`；
* `deg p = deg q`：令 `k = deg (p - (lc p / lc q) q)`。`lc p = lc q` 时
  `∞` 落在 `f = 1` 纤维上，同样 `|S| = deg f + 2 + defect`；`lc p ≠ lc q`
  时 `∞ ∉ S`，`|S| = deg f + 2 + defect + (e_∞ - 1)`，其中
  `e_∞ = deg p - k` 是 `∞` 处的分歧指数。

由此得到统一的不等式 `deg f + 2 ≤ |S|`，以及广义费马约束：若 `p`、`q`、
`q - p` 次数相同且根重数分别全被 `5`、`7`、`11` 整除，则矛盾。这对应亏格 `0`
上没有此类非常数映射。

验收例：`f = X^2` 与 `f = X^2 + 2`（缺陷 `0`、`1`），以及同次的
`f = (X^2 + 1)/(X^2 + 2)`（`lc` 相等）与 `f = (2X^2 + 1)/(X^2 + 1)`
（`lc` 不等，`∞ ∉ S`）。
-/

namespace FormalDerivative

open Polynomial
open scoped BigOperators

variable {K : Type*} [Field K] [DecidableEq K]

/-- 三个纤维以外的分歧点集：`W = p'q - pq'` 的根中不属于 `S_fin` 的点。 -/
noncomputable def ramificationOutside (p q : K[X]) : Finset K :=
  (wronskianNum p q).roots.toFinset \ finiteFiberSet p q

/-- 缺陷 `Σ_{P ∉ S}(e_P - 1)` 的有限部分：在 `S_fin` 以外，
`W` 的重数恰为 `e_P - 1`。 -/
noncomputable def defect (p q : K[X]) : ℕ :=
  (ramificationOutside p q).sum (fun a => rootMultiplicity a (wronskianNum p q))

/-- `S_fin` 上 `η` 的阶和等于 `W` 与 `D` 在 `S_fin` 上的重数差。 -/
theorem sum_logDerivOrder_eq_sum_sub {p q : K[X]} :
    (finiteFiberSet p q).sum (fun a => logDerivOrder p q a) =
      ((finiteFiberSet p q).sum (fun a => rootMultiplicity a (wronskianNum p q)) : ℤ) -
        ((finiteFiberSet p q).sum (fun a => rootMultiplicity a (logDerivDenom p q)) : ℤ) := by
  simp only [logDerivOrder]
  rw [Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum]

/-- `f = 0`、`f = 1` 纤维的并集含于 `S_fin`。 -/
theorem roots_union_subset_finiteFiberSet (p q : K[X]) :
    p.roots.toFinset ∪ (q - p).roots.toFinset ⊆ finiteFiberSet p q := by
  intro a ha
  rcases Finset.mem_union.mp ha with h | h
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
  · exact Finset.mem_union_right _ h

/-- `D = p (q - p)` 的根集含于 `S_fin`。 -/
theorem roots_logDerivDenom_subset {p q : K[X]} (hp : p ≠ 0) (hqp : q - p ≠ 0) :
    (logDerivDenom p q).roots.toFinset ⊆ finiteFiberSet p q := by
  intro a ha
  have hmem : a ∈ (logDerivDenom p q).roots := Multiset.mem_toFinset.mp ha
  have hroot : (logDerivDenom p q).IsRoot a := ((Polynomial.mem_roots').mp hmem).2
  have hmul : (logDerivDenom p q).eval a = 0 := hroot
  rw [logDerivDenom, Polynomial.eval_mul] at hmul
  rcases mul_eq_zero.mp hmul with h | h
  · exact Finset.mem_union_left _ (Finset.mem_union_left _
      ((Multiset.mem_toFinset).mpr ((Polynomial.mem_roots').mpr ⟨hp, h⟩)))
  · exact Finset.mem_union_right _
      ((Multiset.mem_toFinset).mpr ((Polynomial.mem_roots').mpr ⟨hqp, h⟩))

/-- `S_fin` 上 `D` 的重数和等于 `deg D`。 -/
theorem sum_rootMultiplicity_denom_eq_natDegree [IsAlgClosed K] {p q : K[X]}
    (hp : p ≠ 0) (hqp : q - p ≠ 0) :
    (finiteFiberSet p q).sum (fun a => rootMultiplicity a (logDerivDenom p q)) =
      (logDerivDenom p q).natDegree :=
  sum_rootMultiplicity_of_subset (roots_logDerivDenom_subset hp hqp)

/-- `S_fin` 上 `W` 的重数和加上缺陷等于 `deg W`。 -/
theorem sum_rootMultiplicity_num_add_defect [IsAlgClosed K] {p q : K[X]} :
    (finiteFiberSet p q).sum (fun a => rootMultiplicity a (wronskianNum p q)) + defect p q =
      (wronskianNum p q).natDegree := by
  have hsub : (wronskianNum p q).roots.toFinset ⊆
      finiteFiberSet p q ∪ ramificationOutside p q := by
    intro a ha
    by_cases h : a ∈ finiteFiberSet p q
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (by
        rw [ramificationOutside, Finset.mem_sdiff]
        exact ⟨ha, h⟩)
  have h := sum_rootMultiplicity_of_subset (N := wronskianNum p q) hsub
  have hd : Disjoint (finiteFiberSet p q) (ramificationOutside p q) := by
    rw [ramificationOutside]
    exact Finset.disjoint_sdiff
  rw [Finset.sum_union hd] at h
  rw [defect]
  exact h

/-- `q - p` 的次数：`deg p ≠ deg q` 时等于两者最大值。 -/
theorem natDegree_sub_eq_max {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0)
    (hm : p.natDegree ≠ q.natDegree) :
    (q - p).natDegree = max p.natDegree q.natDegree := by
  have hle : (q - p).natDegree ≤ max p.natDegree q.natDegree :=
    le_trans (natDegree_sub_le q p) (by rw [max_comm])
  have hcoeff : (q - p).coeff (max p.natDegree q.natDegree) ≠ 0 := by
    rw [coeff_sub]
    by_cases h : p.natDegree < q.natDegree
    · have hmax : max p.natDegree q.natDegree = q.natDegree := max_eq_right h.le
      rw [hmax, coeff_eq_zero_of_natDegree_lt h, sub_zero]
      exact leadingCoeff_ne_zero.mpr hq
    · have hgt : q.natDegree < p.natDegree := lt_of_le_of_ne (le_of_not_gt h) hm.symm
      have hmax : max p.natDegree q.natDegree = p.natDegree := max_eq_left hgt.le
      rw [hmax, coeff_eq_zero_of_natDegree_lt hgt, zero_sub]
      exact neg_ne_zero.mpr (leadingCoeff_ne_zero.mpr hp)
  exact natDegree_eq_of_le_of_coeff_ne_zero hle hcoeff

/-- `deg p ≠ deg q` 时 `D = p (q - p)` 的次数为 `deg p + max`。 -/
theorem natDegree_logDerivDenom_eq {p q : K[X]}
    (hp : p ≠ 0) (hq : q ≠ 0) (hqp : q - p ≠ 0) (hm : p.natDegree ≠ q.natDegree) :
    (logDerivDenom p q).natDegree = p.natDegree + max p.natDegree q.natDegree := by
  rw [logDerivDenom, natDegree_mul hp hqp, natDegree_sub_eq_max hp hq hm]

/-- `W` 关于两个变元反对称。 -/
theorem wronskianNum_comm (p q : K[X]) : wronskianNum q p = -wronskianNum p q := by
  unfold wronskianNum
  ring

/-- `deg p ≠ deg q` 时 `deg W = deg p + deg q - 1`。 -/
theorem wronskianNum_natDegree_eq [CharZero K] {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0)
    (hN : wronskianNum p q ≠ 0) (hm : p.natDegree ≠ q.natDegree) :
    (wronskianNum p q).natDegree = p.natDegree + q.natDegree - 1 := by
  haveI : HasUniqueDiv K := by
    refine ⟨fun n hn a b h => ?_⟩
    have h' : (n : K) * a = (n : K) * b := by simpa [nsmul_eq_mul] using h
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn) h'
  rcases Nat.eq_zero_or_pos p.natDegree with hmp | hmp
  · obtain ⟨c, hpC⟩ : ∃ c : K, p = C c := ⟨p.coeff 0, eq_C_of_natDegree_eq_zero hmp⟩
    have hc0 : c ≠ 0 := fun h => hp (by rw [hpC, h, C_0])
    have hnpos : 0 < q.natDegree := by omega
    have hw : wronskianNum p q = -(C c * q.derivative) := by
      unfold wronskianNum
      rw [hpC, derivative_C]
      ring
    rw [hw, natDegree_neg, natDegree_C_mul hc0, natDegree_derivative]
    omega
  rcases Nat.eq_zero_or_pos q.natDegree with hmq | hmq
  · obtain ⟨c, hqC⟩ : ∃ c : K, q = C c := ⟨q.coeff 0, eq_C_of_natDegree_eq_zero hmq⟩
    have hc0 : c ≠ 0 := fun h => hq (by rw [hqC, h, C_0])
    have hw : wronskianNum p q = C c * p.derivative := by
      unfold wronskianNum
      rw [hqC, derivative_C]
      ring
    rw [hw, natDegree_C_mul hc0, natDegree_derivative]
    omega
  · have hp' : p.derivative ≠ 0 := derivative_ne_zero.mpr (by omega)
    have hq' : q.derivative ≠ 0 := derivative_ne_zero.mpr (by omega)
    have hP : (p.derivative * q).natDegree = p.natDegree + q.natDegree - 1 := by
      rw [natDegree_mul hp' hq, natDegree_derivative]
      omega
    have hQ : (p * q.derivative).natDegree = p.natDegree + q.natDegree - 1 := by
      rw [natDegree_mul hp hq', natDegree_derivative]
      omega
    have hcoeff1 : (p.derivative * q).coeff (p.natDegree + q.natDegree - 1) =
        p.leadingCoeff * (p.natDegree : K) * q.leadingCoeff := by
      rw [← hP, coeff_natDegree, leadingCoeff_mul, leadingCoeff_derivative]
    have hcoeff2 : (p * q.derivative).coeff (p.natDegree + q.natDegree - 1) =
        p.leadingCoeff * (q.leadingCoeff * (q.natDegree : K)) := by
      rw [← hQ, coeff_natDegree, leadingCoeff_mul, leadingCoeff_derivative]
    have hcoeff : (wronskianNum p q).coeff (p.natDegree + q.natDegree - 1) ≠ 0 := by
      have hne : p.leadingCoeff * q.leadingCoeff *
          ((p.natDegree : K) - (q.natDegree : K)) ≠ 0 :=
        mul_ne_zero
          (mul_ne_zero (leadingCoeff_ne_zero.mpr hp) (leadingCoeff_ne_zero.mpr hq))
          (sub_ne_zero.mpr (fun h => hm (Nat.cast_injective h)))
      unfold wronskianNum
      rw [coeff_sub, hcoeff1, hcoeff2]
      rw [show p.leadingCoeff * (p.natDegree : K) * q.leadingCoeff -
            p.leadingCoeff * (q.leadingCoeff * (q.natDegree : K)) =
          p.leadingCoeff * q.leadingCoeff * ((p.natDegree : K) - (q.natDegree : K)) from by ring]
      exact hne
    have hle : (wronskianNum p q).natDegree ≤ p.natDegree + q.natDegree - 1 := by
      unfold wronskianNum
      exact le_trans (natDegree_sub_le _ _) (by rw [hP, hQ, max_self])
    exact natDegree_eq_of_le_of_coeff_ne_zero hle hcoeff

/-- **`P¹` 上的精确 abc 缺陷公式**：`deg p ≠ deg q`（即 `∞` 是极点或零点）时

`|S| = deg f + 2 + Σ_{P ∉ S}(e_P - 1)`，

其中 `|S|` 计入无穷远点，`defect` 是三个指定纤维以外的总分歧。 -/
theorem fiber_card_eq_degree_add_two_add_defect [IsAlgClosed K] [CharZero K] {p q : K[X]}
    (hp : p ≠ 0) (hq : q ≠ 0) (hcop : IsCoprime p q) (hqp : q - p ≠ 0)
    (hN : wronskianNum p q ≠ 0) (hm : p.natDegree ≠ q.natDegree) :
    (finiteFiberSet p q).card + 1 = max p.natDegree q.natDegree + 2 + defect p q := by
  have h1 := sum_logDerivOrder_finite (p := p) (q := q) hp hq hcop hqp
  have h2 := sum_logDerivOrder_eq_sum_sub (p := p) (q := q)
  have h3 : (finiteFiberSet p q).sum (fun a => rootMultiplicity a (wronskianNum p q)) +
      defect p q = (wronskianNum p q).natDegree := sum_rootMultiplicity_num_add_defect
  have h4 : (finiteFiberSet p q).sum (fun a => rootMultiplicity a (logDerivDenom p q)) =
      (logDerivDenom p q).natDegree := sum_rootMultiplicity_denom_eq_natDegree hp hqp
  have h5 : (logDerivDenom p q).natDegree = p.natDegree + max p.natDegree q.natDegree :=
    natDegree_logDerivDenom_eq hp hq hqp hm
  have h6 : (wronskianNum p q).natDegree = p.natDegree + q.natDegree - 1 :=
    wronskianNum_natDegree_eq hp hq hN hm
  have h3' : (finiteFiberSet p q).sum
      (fun a => ((rootMultiplicity a (wronskianNum p q) : ℕ) : ℤ)) =
      ((wronskianNum p q).natDegree : ℤ) - (defect p q : ℤ) := by
    rw [← Nat.cast_sum]
    have := h3
    omega
  have h4' : (finiteFiberSet p q).sum
      (fun a => ((rootMultiplicity a (logDerivDenom p q) : ℕ) : ℤ)) =
      (p.natDegree : ℤ) + (max p.natDegree q.natDegree : ℤ) := by
    rw [← Nat.cast_sum]
    have h45 : (finiteFiberSet p q).sum (fun a => rootMultiplicity a (logDerivDenom p q)) =
        p.natDegree + max p.natDegree q.natDegree := by rw [h4, h5]
    rw [h45]
    push_cast
    ring
  have h6' : ((wronskianNum p q).natDegree : ℤ) =
      (p.natDegree : ℤ) + (q.natDegree : ℤ) - 1 := by
    have hmn1 : 1 ≤ p.natDegree + q.natDegree := by omega
    rw [h6]
    omega
  have h7 : ((finiteFiberSet p q).card : ℤ) =
      (max p.natDegree q.natDegree : ℤ) + 1 + (defect p q : ℤ) := by
    linarith [h1, h2, h3', h4', h6']
  have h8 : (finiteFiberSet p q).card = max p.natDegree q.natDegree + 1 + defect p q := by
    have h7' : ((finiteFiberSet p q).card : ℤ) =
        ((max p.natDegree q.natDegree + 1 + defect p q : ℕ) : ℤ) := by
      push_cast
      linarith [h7]
    exact_mod_cast h7'
  omega

/-- **不等式**：`deg f + 2 ≤ |S|`（`deg p ≠ deg q` 时）。 -/
theorem degree_add_two_le_fiber_card [IsAlgClosed K] [CharZero K] {p q : K[X]}
    (hp : p ≠ 0) (hq : q ≠ 0) (hcop : IsCoprime p q) (hqp : q - p ≠ 0)
    (hN : wronskianNum p q ≠ 0) (hm : p.natDegree ≠ q.natDegree) :
    max p.natDegree q.natDegree + 2 ≤ (finiteFiberSet p q).card + 1 := by
  have h := fiber_card_eq_degree_add_two_add_defect hp hq hcop hqp hN hm
  omega

/-! ## 同次情形：`∞` 落在三个纤维内

`deg p = deg q` 时 `∞` 不再自动是极点或零点。设
`k = deg (p - (lc p / lc q) q) < deg p`：`lc p = lc q` 时 `∞` 落在 `f = 1`
纤维上，公式与 `deg p ≠ deg q` 相同；`lc p ≠ lc q` 时 `∞ ∉ S`，多出贡献
`e_∞ - 1 = deg p - k - 1`。
-/

section
set_option linter.unusedSectionVars false

/-- 同次时对齐主项系数后的差：`p - (lc p / lc q) q`，其次数记为 `k < deg p`。 -/
noncomputable def leadingDifference (p q : K[X]) : K[X] :=
  p - C (p.leadingCoeff / q.leadingCoeff) * q

/-- 对齐主项系数不改变 Wronskian 分子。 -/
theorem wronskianNum_leadingDifference (p q : K[X]) :
    wronskianNum (leadingDifference p q) q = wronskianNum p q := by
  unfold leadingDifference wronskianNum
  rw [derivative_sub, derivative_C_mul]
  ring

/-- `lc p = lc q` 时 `leadingDifference` 就是 `p - q`。 -/
theorem leadingDifference_eq_sub_of_leadingCoeff_eq {p q : K[X]} (hq : q ≠ 0)
    (hlc : p.leadingCoeff = q.leadingCoeff) :
    leadingDifference p q = p - q := by
  unfold leadingDifference
  rw [hlc, div_self (leadingCoeff_ne_zero.mpr hq), C_1, one_mul]

/-- `W ≠ 0` 时 `leadingDifference ≠ 0`。 -/
theorem leadingDifference_ne_zero {p q : K[X]}
    (hN : wronskianNum p q ≠ 0) : leadingDifference p q ≠ 0 := by
  intro h
  apply hN
  rw [← wronskianNum_leadingDifference p q, h]
  simp [wronskianNum]

/-- 同次时 `deg (p - (lc p / lc q) q) < deg p`。 -/
theorem natDegree_leadingDifference_lt {p q : K[X]} (hq : q ≠ 0)
    (hm : p.natDegree = q.natDegree) (hN : wronskianNum p q ≠ 0) :
    (leadingDifference p q).natDegree < p.natDegree := by
  have hle : (leadingDifference p q).natDegree ≤ p.natDegree := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro N hNlt
    unfold leadingDifference
    rw [coeff_sub, coeff_C_mul,
      coeff_eq_zero_of_natDegree_lt (by omega),
      coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, sub_zero]
  have hcoeff : (leadingDifference p q).coeff p.natDegree = 0 := by
    unfold leadingDifference
    rw [coeff_sub, coeff_C_mul, hm, coeff_natDegree, ← hm, coeff_natDegree, sub_eq_zero]
    exact (div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hq)).symm
  have hne : (leadingDifference p q).natDegree ≠ p.natDegree := by
    intro h
    have h1 : (leadingDifference p q).coeff p.natDegree =
        (leadingDifference p q).leadingCoeff := by
      rw [← h, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (leadingDifference_ne_zero hN) (h1.symm.trans hcoeff)
  exact lt_of_le_of_ne hle hne

/-- 同次时 `deg W = deg p + k - 1`，`k = deg (p - (lc p / lc q) q)`。 -/
theorem natDegree_wronskianNum_eq_of_natDegree_eq [CharZero K] {p q : K[X]}
    (hq : q ≠ 0) (hm : p.natDegree = q.natDegree)
    (hN : wronskianNum p q ≠ 0) :
    (wronskianNum p q).natDegree =
      p.natDegree + (leadingDifference p q).natDegree - 1 := by
  have hp' : leadingDifference p q ≠ 0 := leadingDifference_ne_zero hN
  have hlt : (leadingDifference p q).natDegree < p.natDegree :=
    natDegree_leadingDifference_lt hq hm hN
  have hne : (leadingDifference p q).natDegree ≠ q.natDegree := by omega
  have hN' : wronskianNum (leadingDifference p q) q ≠ 0 := by
    rwa [wronskianNum_leadingDifference]
  have h := wronskianNum_natDegree_eq hp' hq hN' hne
  rw [← hm] at h
  rw [← wronskianNum_leadingDifference p q]
  omega

/-- 同次且 `lc p = lc q` 时 `deg D = deg p + k`。 -/
theorem natDegree_logDerivDenom_eq_of_leadingCoeff_eq {p q : K[X]}
    (hp : p ≠ 0) (hq : q ≠ 0) (hqp : q - p ≠ 0)
    (hlc : p.leadingCoeff = q.leadingCoeff) :
    (logDerivDenom p q).natDegree = p.natDegree + (leadingDifference p q).natDegree := by
  have hpd : leadingDifference p q = p - q := leadingDifference_eq_sub_of_leadingCoeff_eq hq hlc
  have hp' : leadingDifference p q ≠ 0 := by
    rw [hpd, show p - q = -(q - p) by ring]
    exact neg_ne_zero.mpr hqp
  have hqpeq : q - p = -(leadingDifference p q) := by rw [hpd]; ring
  rw [logDerivDenom, hqpeq, natDegree_mul hp (neg_ne_zero.mpr hp'), natDegree_neg]

/-- 同次且 `lc p ≠ lc q` 时 `deg (q - p) = deg p`。 -/
theorem natDegree_sub_eq_of_leadingCoeff_ne {p q : K[X]}
    (hm : p.natDegree = q.natDegree) (hlc : p.leadingCoeff ≠ q.leadingCoeff) :
    (q - p).natDegree = p.natDegree := by
  have hle : (q - p).natDegree ≤ p.natDegree := by
    have h := natDegree_sub_le q p
    rw [← hm, max_self] at h
    exact h
  have hcoeff : (q - p).coeff p.natDegree ≠ 0 := by
    rw [coeff_sub, hm, coeff_natDegree, ← hm, coeff_natDegree]
    exact sub_ne_zero.mpr (Ne.symm hlc)
  exact natDegree_eq_of_le_of_coeff_ne_zero hle hcoeff

/-- 同次且 `lc p ≠ lc q` 时 `deg D = deg p + deg q`。 -/
theorem natDegree_logDerivDenom_eq_of_leadingCoeff_ne {p q : K[X]}
    (hp : p ≠ 0) (hqp : q - p ≠ 0)
    (hm : p.natDegree = q.natDegree) (hlc : p.leadingCoeff ≠ q.leadingCoeff) :
    (logDerivDenom p q).natDegree = p.natDegree + q.natDegree := by
  rw [logDerivDenom, natDegree_mul hp hqp, natDegree_sub_eq_of_leadingCoeff_ne hm hlc, hm]

/-- 通用恒等式：`|S_fin| = deg q - deg W + deg D + defect`（两种次数关系共用）。 -/
theorem fiber_card_eq_natDegree_add_denom_sub_num [IsAlgClosed K] [CharZero K]
    {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0) (hcop : IsCoprime p q) (hqp : q - p ≠ 0) :
    ((finiteFiberSet p q).card : ℤ) =
      (q.natDegree : ℤ) - ((wronskianNum p q).natDegree : ℤ) +
        ((logDerivDenom p q).natDegree : ℤ) + (defect p q : ℤ) := by
  have h1 := sum_logDerivOrder_finite (p := p) (q := q) hp hq hcop hqp
  have h2 := sum_logDerivOrder_eq_sum_sub (p := p) (q := q)
  have h3 := sum_rootMultiplicity_num_add_defect (p := p) (q := q)
  have h4 := sum_rootMultiplicity_denom_eq_natDegree (p := p) (q := q) hp hqp
  have h3' : (finiteFiberSet p q).sum
      (fun a => ((rootMultiplicity a (wronskianNum p q) : ℕ) : ℤ)) =
      ((wronskianNum p q).natDegree : ℤ) - (defect p q : ℤ) := by
    rw [← Nat.cast_sum]
    have := h3
    omega
  have h4' : (finiteFiberSet p q).sum
      (fun a => ((rootMultiplicity a (logDerivDenom p q) : ℕ) : ℤ)) =
      ((logDerivDenom p q).natDegree : ℤ) := by
    rw [← Nat.cast_sum, h4]
  linarith [h1, h2, h3', h4']

/-- 同次且 `lc p = lc q`（`∞` 落在 `f = 1` 纤维）：`|S| = deg f + 2 + defect`。 -/
theorem fiber_card_eq_degree_add_two_add_defect_of_leadingCoeff_eq [IsAlgClosed K]
    [CharZero K] {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0) (hcop : IsCoprime p q)
    (hqp : q - p ≠ 0) (hN : wronskianNum p q ≠ 0) (hm : p.natDegree = q.natDegree)
    (hlc : p.leadingCoeff = q.leadingCoeff) :
    (finiteFiberSet p q).card + 1 = p.natDegree + 2 + defect p q := by
  have hbase := fiber_card_eq_natDegree_add_denom_sub_num hp hq hcop hqp
  have hW := natDegree_wronskianNum_eq_of_natDegree_eq hq hm hN
  have hD := natDegree_logDerivDenom_eq_of_leadingCoeff_eq hp hq hqp hlc
  have hlt := natDegree_leadingDifference_lt hq hm hN
  have hDW : ((logDerivDenom p q).natDegree : ℤ) -
      ((wronskianNum p q).natDegree : ℤ) = 1 := by
    have h1 : ((wronskianNum p q).natDegree : ℤ) =
        (p.natDegree : ℤ) + ((leadingDifference p q).natDegree : ℤ) - 1 := by
      rw [hW]
      omega
    have h2 : ((logDerivDenom p q).natDegree : ℤ) =
        (p.natDegree : ℤ) + ((leadingDifference p q).natDegree : ℤ) := by
      rw [hD]
      push_cast
      ring
    linarith
  have hcard : ((finiteFiberSet p q).card : ℤ) =
      (p.natDegree : ℤ) + 1 + (defect p q : ℤ) := by
    have hq' : (q.natDegree : ℤ) = (p.natDegree : ℤ) := by rw [hm]
    linarith [hbase, hDW, hq']
  have hcard' : (finiteFiberSet p q).card = p.natDegree + 1 + defect p q := by
    have h7' : ((finiteFiberSet p q).card : ℤ) =
        ((p.natDegree + 1 + defect p q : ℕ) : ℤ) := by
      push_cast
      linarith [hcard]
    exact_mod_cast h7'
  omega

/-- 同次且 `lc p ≠ lc q`（`∞ ∉ S`）：`|S_fin| + k = 2 deg p + 1 + defect`。 -/
theorem fiber_card_eq_of_leadingCoeff_ne [IsAlgClosed K] [CharZero K] {p q : K[X]}
    (hp : p ≠ 0) (hq : q ≠ 0) (hcop : IsCoprime p q) (hqp : q - p ≠ 0)
    (hN : wronskianNum p q ≠ 0) (hm : p.natDegree = q.natDegree)
    (hlc : p.leadingCoeff ≠ q.leadingCoeff) :
    (finiteFiberSet p q).card + (leadingDifference p q).natDegree =
      2 * p.natDegree + 1 + defect p q := by
  have hbase := fiber_card_eq_natDegree_add_denom_sub_num hp hq hcop hqp
  have hW := natDegree_wronskianNum_eq_of_natDegree_eq hq hm hN
  have hD := natDegree_logDerivDenom_eq_of_leadingCoeff_ne hp hqp hm hlc
  have hlt := natDegree_leadingDifference_lt hq hm hN
  have hcard : ((finiteFiberSet p q).card : ℤ) +
      ((leadingDifference p q).natDegree : ℤ) =
      (2 * p.natDegree : ℤ) + 1 + (defect p q : ℤ) := by
    have hq' : (q.natDegree : ℤ) = (p.natDegree : ℤ) := by rw [hm]
    have hW' : ((wronskianNum p q).natDegree : ℤ) =
        (p.natDegree : ℤ) + ((leadingDifference p q).natDegree : ℤ) - 1 := by
      rw [hW]
      omega
    have hD' : ((logDerivDenom p q).natDegree : ℤ) =
        (p.natDegree : ℤ) + (q.natDegree : ℤ) := by
      rw [hD]
      push_cast
      ring
    linarith [hbase, hq', hW', hD']
  have hcard' : (finiteFiberSet p q).card + (leadingDifference p q).natDegree =
      2 * p.natDegree + 1 + defect p q := by
    have h7' : (((finiteFiberSet p q).card +
        (leadingDifference p q).natDegree : ℕ) : ℤ) =
        ((2 * p.natDegree + 1 + defect p q : ℕ) : ℤ) := by
      push_cast
      linarith [hcard]
    exact_mod_cast h7'
  omega

/-- **同次情形的精确公式（统一形式）**：

`|S| = deg f + 2 + defect + extra`，其中 `extra = 0`（`lc p = lc q`，`∞ ∈ S`）
或 `extra = e_∞ - 1 = k - 1`（`lc p ≠ lc q`，`∞ ∉ S`，`e_∞ = deg p - k`）。 -/
theorem fiber_card_eq_degree_add_two_add_defect_of_equal_degree [IsAlgClosed K]
    [CharZero K] {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0) (hcop : IsCoprime p q)
    (hqp : q - p ≠ 0) (hN : wronskianNum p q ≠ 0) (hm : p.natDegree = q.natDegree) :
    (finiteFiberSet p q).card + (if p.leadingCoeff = q.leadingCoeff then 1 else 0) =
      p.natDegree + 2 + defect p q +
        (if p.leadingCoeff = q.leadingCoeff then 0
         else p.natDegree - (leadingDifference p q).natDegree - 1) := by
  by_cases hlc : p.leadingCoeff = q.leadingCoeff
  · rw [ite_eq_left hlc, ite_eq_left hlc]
    have h := fiber_card_eq_degree_add_two_add_defect_of_leadingCoeff_eq hp hq hcop hqp hN hm hlc
    omega
  · rw [ite_eq_right hlc, ite_eq_right hlc]
    have h := fiber_card_eq_of_leadingCoeff_ne hp hq hcop hqp hN hm hlc
    have hlt := natDegree_leadingDifference_lt hq hm hN
    omega

/-- 同次情形的 abc 不等式：`deg f + 2 ≤ |S|`。 -/
theorem degree_add_two_le_fiber_card_of_equal_degree [IsAlgClosed K] [CharZero K]
    {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0) (hcop : IsCoprime p q) (hqp : q - p ≠ 0)
    (hN : wronskianNum p q ≠ 0) (hm : p.natDegree = q.natDegree) :
    p.natDegree + 2 ≤ (finiteFiberSet p q).card +
      (if p.leadingCoeff = q.leadingCoeff then 1 else 0) := by
  by_cases hlc : p.leadingCoeff = q.leadingCoeff
  · rw [ite_eq_left hlc]
    have h := fiber_card_eq_degree_add_two_add_defect_of_leadingCoeff_eq hp hq hcop hqp hN hm hlc
    omega
  · rw [ite_eq_right hlc]
    have h := fiber_card_eq_of_leadingCoeff_ne hp hq hcop hqp hN hm hlc
    have hlt := natDegree_leadingDifference_lt hq hm hN
    omega

end

/-- **广义费马约束（亏格 `0`）**：若 `p`、`q`、`q - p` 次数相同，且根重数分别
全被 `5`、`7`、`11` 整除，则不存在这样的非常数映射。 -/
theorem no_equal_degree_fermat_triple [IsAlgClosed K] [CharZero K] {p q : K[X]} {H : ℕ}
    (hp : p ≠ 0) (hq : q ≠ 0) (hcop : IsCoprime p q) (hqp : q - p ≠ 0)
    (hN : wronskianNum p q ≠ 0)
    (hpdeg : p.natDegree = H) (hqdeg : q.natDegree = H)
    (hqpdeg : (q - p).natDegree = H)
    (h5 : ∀ a ∈ p.roots.toFinset, 5 ∣ p.rootMultiplicity a)
    (h7 : ∀ a ∈ q.roots.toFinset, 7 ∣ q.rootMultiplicity a)
    (h11 : ∀ a ∈ (q - p).roots.toFinset, 11 ∣ (q - p).rootMultiplicity a) :
    False := by
  have hcard : (finiteFiberSet p q).card =
      p.roots.toFinset.card + q.roots.toFinset.card + (q - p).roots.toFinset.card := by
    unfold finiteFiberSet
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
    · exact roots_disjoint_of_isCoprime hp hq hcop
    · exact Finset.disjoint_union_left.mpr
        ⟨roots_disjoint_sub_left hp hqp hcop, roots_disjoint_sub_right hq hqp hcop⟩
  have h5le : 5 * p.roots.toFinset.card ≤ H := by
    have hsum : p.roots.toFinset.sum (fun a => p.rootMultiplicity a) = p.natDegree :=
      sum_rootMultiplicity_eq_natDegree
    have hterm : ∀ a ∈ p.roots.toFinset, 5 ≤ p.rootMultiplicity a := by
      intro a ha
      have hpos : 0 < p.rootMultiplicity a :=
        (rootMultiplicity_pos hp).mpr
          ((Polynomial.mem_roots hp).mp (Multiset.mem_toFinset.mp ha))
      have := h5 a ha
      omega
    have hstep : 5 * p.roots.toFinset.card = p.roots.toFinset.sum (fun _ => (5 : ℕ)) := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hstep, ← hpdeg, ← hsum]
    exact Finset.sum_le_sum hterm
  have h7le : 7 * q.roots.toFinset.card ≤ H := by
    have hsum : q.roots.toFinset.sum (fun a => q.rootMultiplicity a) = q.natDegree :=
      sum_rootMultiplicity_eq_natDegree
    have hterm : ∀ a ∈ q.roots.toFinset, 7 ≤ q.rootMultiplicity a := by
      intro a ha
      have hpos : 0 < q.rootMultiplicity a :=
        (rootMultiplicity_pos hq).mpr
          ((Polynomial.mem_roots hq).mp (Multiset.mem_toFinset.mp ha))
      have := h7 a ha
      omega
    have hstep : 7 * q.roots.toFinset.card = q.roots.toFinset.sum (fun _ => (7 : ℕ)) := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hstep, ← hqdeg, ← hsum]
    exact Finset.sum_le_sum hterm
  have h11le : 11 * (q - p).roots.toFinset.card ≤ H := by
    have hsum : (q - p).roots.toFinset.sum (fun a => (q - p).rootMultiplicity a) =
        (q - p).natDegree := sum_rootMultiplicity_eq_natDegree
    have hterm : ∀ a ∈ (q - p).roots.toFinset, 11 ≤ (q - p).rootMultiplicity a := by
      intro a ha
      have hpos : 0 < (q - p).rootMultiplicity a :=
        (rootMultiplicity_pos hqp).mpr
          ((Polynomial.mem_roots hqp).mp (Multiset.mem_toFinset.mp ha))
      have := h11 a ha
      omega
    have hstep : 11 * (q - p).roots.toFinset.card =
        (q - p).roots.toFinset.sum (fun _ => (11 : ℕ)) := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hstep, ← hqpdeg, ← hsum]
    exact Finset.sum_le_sum hterm
  have hlow : H + 1 ≤ (finiteFiberSet p q).card := by
    have hN' : wronskianNum q p ≠ 0 := by
      rw [wronskianNum_comm]
      exact neg_ne_zero.mpr hN
    have h := fiber_card_ge_max_add_one hp hq hcop hqp hN hN'
    have hmax : max p.natDegree q.natDegree = H := by rw [hpdeg, hqdeg, max_self]
    rwa [hmax] at h
  omega

/-! ## 验收例：`f = X^2` 取等，`f = X^2 + 2` 恰差 `1`

两者的映射次数都是 `2`，`∞` 都是极点。`f = X^2` 的分歧点 `X = 0` 落在 `f = 0`
纤维上，故缺陷 `0`；`f = X^2 + 2` 把该像移到 `2`，分歧点落在三个纤维之外，
故缺陷 `1`。
-/

section Examples

/-- `f = X^2` 的对数微分分子为 `2X`。 -/
lemma wronskianNum_X_sq :
    wronskianNum ((Polynomial.X : ℂ[X]) ^ 2) 1 = 2 * Polynomial.X := by
  unfold wronskianNum
  simp
  norm_num

/-- `f = X^2 + 2` 的对数微分分子为 `2X`。 -/
lemma wronskianNum_X_sq_add_two :
    wronskianNum ((Polynomial.X : ℂ[X]) ^ 2 + 2) 1 = 2 * Polynomial.X := by
  unfold wronskianNum
  simp
  norm_num

/-- `(2X)` 的根集为 `{0}`。 -/
lemma roots_two_mul_X :
    ((2 : ℂ[X]) * Polynomial.X).roots.toFinset = {(0 : ℂ)} := by
  have hfac : (2 : ℂ[X]) = Polynomial.C 2 := rfl
  ext a
  rw [hfac, Polynomial.roots_C_mul Polynomial.X (by norm_num : (2 : ℂ) ≠ 0)]
  simp only [Multiset.mem_toFinset, Finset.mem_singleton]
  rw [Polynomial.mem_roots Polynomial.X_ne_zero]
  simp

/-- `f = X^2` 的缺陷为 `0`：分歧点 `0` 在 `f = 0` 纤维上。 -/
theorem defect_X_sq : defect ((Polynomial.X : ℂ[X]) ^ 2) 1 = 0 := by
  rw [defect, ramificationOutside, wronskianNum_X_sq, roots_two_mul_X]
  apply Finset.sum_eq_zero
  intro a ha
  rw [Finset.mem_sdiff, Finset.mem_singleton] at ha
  obtain ⟨rfl, hS⟩ := ha
  refine absurd ?_ hS
  unfold finiteFiberSet
  refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (pow_ne_zero 2 Polynomial.X_ne_zero)]
  simp

/-- `0` 不属于 `f = X^2 + 2` 的三个纤维。 -/
lemma zero_not_mem_finiteFiberSet_X_sq_add_two :
    (0 : ℂ) ∉ finiteFiberSet ((Polynomial.X : ℂ[X]) ^ 2 + 2) 1 := by
  intro hS
  have e1 : (((Polynomial.X : ℂ[X]) ^ 2 + 2)).eval (0 : ℂ) = 2 := by simp
  have e2 : ((1 : ℂ[X])).eval (0 : ℂ) = 1 := by simp
  have e3 : ((1 - ((Polynomial.X : ℂ[X]) ^ 2 + 2))).eval (0 : ℂ) = -1 := by
    simp
    norm_num
  unfold finiteFiberSet at hS
  rcases Finset.mem_union.mp hS with h | h
  · rcases Finset.mem_union.mp h with h | h
    · have hroot := ((Polynomial.mem_roots').mp (Multiset.mem_toFinset.mp h)).2
      rw [Polynomial.IsRoot.def, e1] at hroot
      norm_num at hroot
    · have hroot := ((Polynomial.mem_roots').mp (Multiset.mem_toFinset.mp h)).2
      rw [Polynomial.IsRoot.def, e2] at hroot
      norm_num at hroot
  · have hroot := ((Polynomial.mem_roots').mp (Multiset.mem_toFinset.mp h)).2
    rw [Polynomial.IsRoot.def, e3] at hroot
    norm_num at hroot

/-- `f = X^2 + 2` 的缺陷为 `1`：分歧点 `0` 的像为 `2`，不在三个纤维中。 -/
theorem defect_X_sq_add_two : defect ((Polynomial.X : ℂ[X]) ^ 2 + 2) 1 = 1 := by
  rw [defect, ramificationOutside, wronskianNum_X_sq_add_two, roots_two_mul_X]
  have hset : ({(0 : ℂ)} : Finset ℂ) \
      finiteFiberSet ((Polynomial.X : ℂ[X]) ^ 2 + 2) 1 = {(0 : ℂ)} := by
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl, -⟩
      rfl
    · intro h
      subst h
      exact ⟨rfl, zero_not_mem_finiteFiberSet_X_sq_add_two⟩
  rw [hset, Finset.sum_singleton]
  have hfac : (2 : ℂ[X]) = Polynomial.C 2 := rfl
  rw [hfac, rootMultiplicity_C_mul (by norm_num : (2 : ℂ) ≠ 0)]
  rw [show (Polynomial.X : ℂ[X]) = Polynomial.X - Polynomial.C 0 from by simp,
    Polynomial.rootMultiplicity_X_sub_C_self]

/-- 验收 1：`f = X^2` 取等，`|S| = deg f + 2 = 4`。 -/
theorem fiber_card_X_sq :
    (finiteFiberSet ((Polynomial.X : ℂ[X]) ^ 2) 1).card + 1 = 4 := by
  have h := fiber_card_eq_degree_add_two_add_defect (p := (Polynomial.X : ℂ[X]) ^ 2) (q := 1)
    (pow_ne_zero 2 Polynomial.X_ne_zero) one_ne_zero isCoprime_one_right
    (by
      intro h0
      have := congrArg (fun r : ℂ[X] => Polynomial.eval (0 : ℂ) r) h0
      simp at this)
    (by
      rw [wronskianNum_X_sq]
      exact mul_ne_zero (by
        rw [show (2 : ℂ[X]) = Polynomial.C 2 from rfl]
        exact Polynomial.C_ne_zero.mpr (by norm_num)) Polynomial.X_ne_zero)
    (by simp)
  rw [h, defect_X_sq]
  norm_num

/-- 验收 2：`f = X^2 + 2` 恰差 `1`，`|S| = deg f + 3 = 5`。 -/
theorem fiber_card_X_sq_add_two :
    (finiteFiberSet ((Polynomial.X : ℂ[X]) ^ 2 + 2) 1).card + 1 = 5 := by
  have hdeg : ((Polynomial.X : ℂ[X]) ^ 2 + 2).natDegree = 2 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simp)]
    simp
  have h := fiber_card_eq_degree_add_two_add_defect
    (p := (Polynomial.X : ℂ[X]) ^ 2 + 2) (q := 1)
    (by
      intro h0
      have := congrArg (fun r : ℂ[X] => Polynomial.eval (0 : ℂ) r) h0
      simp at this) one_ne_zero isCoprime_one_right
    (by
      intro h0
      have := congrArg (fun r : ℂ[X] => Polynomial.eval (0 : ℂ) r) h0
      simp at this
      norm_num at this)
    (by
      rw [wronskianNum_X_sq_add_two]
      exact mul_ne_zero (by norm_num) Polynomial.X_ne_zero)
    (by
      rw [hdeg]
      norm_num)
  rw [h, defect_X_sq_add_two, hdeg]
  norm_num

end Examples

/-! ## 同次情形的验收例

两个例子都取 `deg f = 2`：

* `f = (X^2 + 1)/(X^2 + 2)`：首项系数相等（`∞` 落在 `f = 1` 纤维），`|S| = 5`；
* `f = (2X^2 + 1)/(X^2 + 1)`：首项系数不等（`∞ ∉ S`，`e_∞ = 2`），`|S| = 5`
  （`2·2 + 1 + 0 - 0 = 5`）。
-/

section ExamplesEqualDegree

/-- 例一的分子：`X^2 + 1`。 -/
noncomputable def pEx1 : ℂ[X] := (X : ℂ[X]) ^ 2 + 1

/-- 例一的分母：`X^2 + 2`。 -/
noncomputable def qEx1 : ℂ[X] := (X : ℂ[X]) ^ 2 + 2

/-- 例二的分子：`2X^2 + 1`。 -/
noncomputable def pEx2 : ℂ[X] := 2 * (X : ℂ[X]) ^ 2 + 1

/-- 例二的分母：`X^2 + 1`。 -/
noncomputable def qEx2 : ℂ[X] := (X : ℂ[X]) ^ 2 + 1

lemma natDegree_pEx1 : pEx1.natDegree = 2 := by unfold pEx1; compute_degree!
lemma natDegree_qEx1 : qEx1.natDegree = 2 := by unfold qEx1; compute_degree!
lemma natDegree_pEx2 : pEx2.natDegree = 2 := by unfold pEx2; compute_degree!
lemma natDegree_qEx2 : qEx2.natDegree = 2 := by unfold qEx2; compute_degree!

lemma ne_zero_of_natDegree_two {p : ℂ[X]} (h : p.natDegree = 2) : p ≠ 0 := by
  intro hp
  have h' : p.natDegree = 0 := by rw [hp]; simp
  omega

lemma leadingCoeff_eq_of_coeff_two {p : ℂ[X]} (hdeg : p.natDegree = 2) {c : ℂ}
    (hc : p.coeff 2 = c) : p.leadingCoeff = c := by
  unfold Polynomial.leadingCoeff
  rw [hdeg, hc]

lemma leadingCoeff_pEx1 : pEx1.leadingCoeff = 1 := by
  refine leadingCoeff_eq_of_coeff_two natDegree_pEx1 ?_
  unfold pEx1
  simp [Polynomial.coeff_one]

lemma leadingCoeff_qEx1 : qEx1.leadingCoeff = 1 := by
  refine leadingCoeff_eq_of_coeff_two natDegree_qEx1 ?_
  unfold qEx1
  simp

lemma leadingCoeff_pEx2 : pEx2.leadingCoeff = 2 := by
  refine leadingCoeff_eq_of_coeff_two natDegree_pEx2 ?_
  unfold pEx2
  simp [Polynomial.coeff_one]

lemma leadingCoeff_qEx2 : qEx2.leadingCoeff = 1 := by
  refine leadingCoeff_eq_of_coeff_two natDegree_qEx2 ?_
  unfold qEx2
  simp [Polynomial.coeff_one]

lemma wronskianNum_ex1 : wronskianNum pEx1 qEx1 = 2 * X := by
  unfold wronskianNum pEx1 qEx1
  simp
  ring

lemma wronskianNum_ex2 : wronskianNum pEx2 qEx2 = 2 * X := by
  unfold wronskianNum pEx2 qEx2
  simp
  ring

lemma isCoprime_ex1 : IsCoprime pEx1 qEx1 := by
  refine ⟨-1, 1, ?_⟩
  unfold pEx1 qEx1
  ring

lemma isCoprime_ex2 : IsCoprime pEx2 qEx2 := by
  refine ⟨-1, 2, ?_⟩
  unfold pEx2 qEx2
  ring

lemma sub_ne_zero_ex1 : qEx1 - pEx1 ≠ 0 := by
  intro h
  have h2 := congrArg (fun r : ℂ[X] => r.eval (0 : ℂ)) h
  simp [pEx1, qEx1] at h2
  norm_num at h2

lemma sub_ne_zero_ex2 : qEx2 - pEx2 ≠ 0 := by
  intro h
  have h2 := congrArg (fun r : ℂ[X] => r.coeff 2) h
  unfold pEx2 qEx2 at h2
  simp at h2
  norm_num at h2

lemma two_ne_zero_poly : (2 : ℂ[X]) ≠ 0 := by
  rw [show (2 : ℂ[X]) = Polynomial.C 2 from rfl]
  exact Polynomial.C_ne_zero.mpr (by norm_num)

lemma wronskian_ne_zero_ex1 : wronskianNum pEx1 qEx1 ≠ 0 := by
  rw [wronskianNum_ex1]
  exact mul_ne_zero two_ne_zero_poly X_ne_zero

lemma wronskian_ne_zero_ex2 : wronskianNum pEx2 qEx2 ≠ 0 := by
  rw [wronskianNum_ex2]
  exact mul_ne_zero two_ne_zero_poly X_ne_zero

/-- 例一：`0` 不属于三个纤维（`f(0) = 1/2`）。 -/
lemma zero_not_mem_ex1 : (0 : ℂ) ∉ finiteFiberSet pEx1 qEx1 := by
  intro hS
  have e1 : pEx1.eval (0 : ℂ) = 1 := by simp [pEx1]
  have e2 : qEx1.eval (0 : ℂ) = 2 := by simp [qEx1]
  have e3 : (qEx1 - pEx1).eval (0 : ℂ) = 1 := by
    simp [pEx1, qEx1]
    norm_num
  unfold finiteFiberSet at hS
  rcases Finset.mem_union.mp hS with h | h
  · rcases Finset.mem_union.mp h with h | h
    · have hroot := ((Polynomial.mem_roots').mp (Multiset.mem_toFinset.mp h)).2
      rw [Polynomial.IsRoot.def, e1] at hroot
      norm_num at hroot
    · have hroot := ((Polynomial.mem_roots').mp (Multiset.mem_toFinset.mp h)).2
      rw [Polynomial.IsRoot.def, e2] at hroot
      norm_num at hroot
  · have hroot := ((Polynomial.mem_roots').mp (Multiset.mem_toFinset.mp h)).2
    rw [Polynomial.IsRoot.def, e3] at hroot
    norm_num at hroot

/-- 例二：`0` 属于 `f = 1` 纤维（`q - p = -X^2`）。 -/
lemma zero_mem_ex2 : (0 : ℂ) ∈ finiteFiberSet pEx2 qEx2 := by
  have hsub : qEx2 - pEx2 = -(X : ℂ[X]) ^ 2 := by unfold pEx2 qEx2; ring
  unfold finiteFiberSet
  refine Finset.mem_union_right _ ?_
  rw [hsub, roots_toFinset_neg, Multiset.mem_toFinset,
    Polynomial.mem_roots (pow_ne_zero 2 X_ne_zero)]
  simp

/-- 例一的缺陷为 `1`：分歧点 `X = 0` 的像为 `2`，不在三个纤维中。 -/
theorem defect_ex1 : defect pEx1 qEx1 = 1 := by
  rw [defect, ramificationOutside, wronskianNum_ex1, roots_two_mul_X]
  have hset : ({(0 : ℂ)} : Finset ℂ) \ finiteFiberSet pEx1 qEx1 = {(0 : ℂ)} := by
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl, -⟩
      rfl
    · intro h
      subst h
      exact ⟨rfl, zero_not_mem_ex1⟩
  rw [hset, Finset.sum_singleton]
  have hfac : (2 : ℂ[X]) = Polynomial.C 2 := rfl
  rw [hfac, rootMultiplicity_C_mul (by norm_num : (2 : ℂ) ≠ 0)]
  rw [show (Polynomial.X : ℂ[X]) = Polynomial.X - Polynomial.C 0 from by simp,
    Polynomial.rootMultiplicity_X_sub_C_self]

/-- 例二的缺陷为 `0`：分歧点 `X = 0` 落在 `f = 1` 纤维上。 -/
theorem defect_ex2 : defect pEx2 qEx2 = 0 := by
  rw [defect, ramificationOutside, wronskianNum_ex2, roots_two_mul_X]
  apply Finset.sum_eq_zero
  intro a ha
  obtain ⟨ha1, ha2⟩ := Finset.mem_sdiff.mp ha
  rw [Finset.mem_singleton] at ha1
  subst ha1
  exact absurd zero_mem_ex2 ha2

/-- 例二中 `k = 0`：`p - (lc p / lc q) q = -1`。 -/
lemma leadingDifference_ex2 : leadingDifference pEx2 qEx2 = -1 := by
  unfold leadingDifference
  rw [leadingCoeff_pEx2, leadingCoeff_qEx2,
    show (2 : ℂ) / 1 = 2 from by norm_num,
    show Polynomial.C (2 : ℂ) = (2 : ℂ[X]) from rfl]
  unfold pEx2 qEx2
  ring

lemma natDegree_leadingDifference_ex2 : (leadingDifference pEx2 qEx2).natDegree = 0 := by
  rw [leadingDifference_ex2]
  simp

/-- 验收 1（`lc` 相等，`∞ ∈ S`）：`|S| = 2 + 2 + 1 = 5`。 -/
theorem fiber_card_ex1 : (finiteFiberSet pEx1 qEx1).card + 1 = 5 := by
  have h := fiber_card_eq_degree_add_two_add_defect_of_leadingCoeff_eq
    (p := pEx1) (q := qEx1) (ne_zero_of_natDegree_two natDegree_pEx1)
    (ne_zero_of_natDegree_two natDegree_qEx1) isCoprime_ex1 sub_ne_zero_ex1
    wronskian_ne_zero_ex1 (by rw [natDegree_pEx1, natDegree_qEx1])
    (by rw [leadingCoeff_pEx1, leadingCoeff_qEx1])
  rw [h, defect_ex1, natDegree_pEx1]

/-- 验收 2（`lc` 不等，`∞ ∉ S`）：`|S| = 2·2 + 1 + 0 - 0 = 5`。 -/
theorem fiber_card_ex2 : (finiteFiberSet pEx2 qEx2).card = 5 := by
  have h := fiber_card_eq_of_leadingCoeff_ne
    (p := pEx2) (q := qEx2) (ne_zero_of_natDegree_two natDegree_pEx2)
    (ne_zero_of_natDegree_two natDegree_qEx2) isCoprime_ex2 sub_ne_zero_ex2
    wronskian_ne_zero_ex2 (by rw [natDegree_pEx2, natDegree_qEx2])
    (by
      rw [leadingCoeff_pEx2, leadingCoeff_qEx2]
      norm_num)
  rw [defect_ex2, natDegree_pEx2, natDegree_leadingDifference_ex2] at h
  norm_num at h
  exact h

end ExamplesEqualDegree

end FormalDerivative
