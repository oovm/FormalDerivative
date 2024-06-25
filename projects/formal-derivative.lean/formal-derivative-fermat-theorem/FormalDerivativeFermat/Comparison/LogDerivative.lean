import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Multiplicity
import Mathlib.Tactic.LinearCombination
import FormalDerivative.Algebra.WronskianChain

/-!
# 根重数比较引理

对数微分局部阶的第一步是一个纯代数事实：若 `p` 在 `a` 处的根重数严格小于
`q` 的重数，则 `p + q` 的重数等于 `p` 的重数。

证明不展开 `rootMultiplicity` 的多项式定义，而是把它化为
`(X - C a)` 的 `multiplicity`，再用乘法重数在严格比较下的加法公式。
-/

namespace FormalDerivative

open Polynomial
open scoped BigOperators

variable {K : Type*} [Field K] [DecidableEq K]

/-- 取负不改变根重数（通过乘法重数）。 -/
theorem rootMultiplicity_neg_poly (p : K[X]) (a : K) :
    (-p).rootMultiplicity a = p.rootMultiplicity a := by
  rw [Polynomial.rootMultiplicity_eq_multiplicity,
    Polynomial.rootMultiplicity_eq_multiplicity]
  by_cases hp : p = 0
  · simp [hp]
  · have hneg : -p ≠ 0 := neg_ne_zero.mpr hp
    rw [ite_eq_right hp, ite_eq_right hneg, multiplicity_neg]

/-- 根重数比较：若 `p` 在 `a` 的重数严格小于 `q`，则 `p + q` 的重数等于 `p` 的重数。 -/
theorem rootMultiplicity_add_eq_left_of_lt {p q : K[X]} {a : K}
    (hp : p ≠ 0) (hlt : p.rootMultiplicity a < q.rootMultiplicity a) :
    (p + q).rootMultiplicity a = p.rootMultiplicity a := by
  have hq : q ≠ 0 := by
    rintro rfl
    simp at hlt
  have hpq : p + q ≠ 0 := by
    intro h0
    have hqeq : q = -p := by linear_combination h0
    have hsame : q.rootMultiplicity a = p.rootMultiplicity a := by
      rw [hqeq, rootMultiplicity_neg_poly]
    rw [hsame] at hlt
    exact (Nat.lt_irrefl _) hlt
  have hp_mult : multiplicity (X - C a) p = p.rootMultiplicity a := by
    rw [Polynomial.rootMultiplicity_eq_multiplicity, ite_eq_right hp]
  have hq_mult : multiplicity (X - C a) q = q.rootMultiplicity a := by
    rw [Polynomial.rootMultiplicity_eq_multiplicity, ite_eq_right hq]
  have hsum : multiplicity (X - C a) (p + q) = multiplicity (X - C a) p := by
    rw [add_comm]
    exact (finiteMultiplicity_X_sub_C a hp).multiplicity_add_of_gt
      (by rw [hp_mult, hq_mult]; exact hlt)
  rw [Polynomial.rootMultiplicity_eq_multiplicity, Polynomial.rootMultiplicity_eq_multiplicity,
    ite_eq_right hpq, ite_eq_right hp, hsum]

/-- `p` 在 `a` 有根且 `p ≠ 0` 时其导数非零：否则 `p` 为常数，与它有根矛盾。 -/
theorem derivative_ne_zero_of_isRoot [CharZero K] {p : K[X]} {a : K}
    (hp : p ≠ 0) (ha : p.IsRoot a) : p.derivative ≠ 0 := by
  intro hder
  have hdeg : p.natDegree = 0 := Polynomial.derivative_eq_zero.mp hder
  have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
  have hc : p.coeff 0 = 0 := by
    have h := Polynomial.IsRoot.def.mp ha
    rw [hpC, Polynomial.eval_C] at h
    exact h
  apply hp
  rw [hpC, hc, Polynomial.C_0]

/-- 互素多项式不会有公共根。 -/
theorem not_isRoot_right_of_isCoprime {p q : K[X]} {a : K}
    (hcop : IsCoprime p q) (ha : p.IsRoot a) : ¬ q.IsRoot a := by
  intro hqroot
  obtain ⟨u, v, huv⟩ := hcop
  have h1 : p.eval a = 0 := Polynomial.IsRoot.def.mp ha
  have h2 : q.eval a = 0 := Polynomial.IsRoot.def.mp hqroot
  have h := congrArg (Polynomial.eval a) huv
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_one,
    h1, h2, mul_zero, mul_zero, add_zero] at h
  exact zero_ne_one h

/-- 对数微分在 `f = 0` 纤维处的分子重数。

若 `a` 是 `p` 的根、`p, q` 互素，则 Wronskian 分子 `p' * q - p * q'` 在 `a` 的重数
比 `p` 少一：`p' * q` 贡献 `e - 1`，而 `p * q'` 的重数至少为 `e`，差取较小者。 -/
theorem rootMultiplicity_wronskian_of_root [CharZero K] {p q : K[X]}
    (hp : p ≠ 0) (hq : q ≠ 0) (hcop : IsCoprime p q) {a : K} (ha : p.IsRoot a) :
    rootMultiplicity a (p.derivative * q - p * q.derivative) =
      rootMultiplicity a p - 1 := by
  have hqa : ¬ q.IsRoot a := not_isRoot_right_of_isCoprime hcop ha
  have hp' : p.derivative ≠ 0 := derivative_ne_zero_of_isRoot hp ha
  have h1 : rootMultiplicity a (p.derivative * q) = rootMultiplicity a p - 1 := by
    rw [rootMultiplicity_mul (mul_ne_zero hp' hq),
      Polynomial.derivative_rootMultiplicity_of_root ha, rootMultiplicity_eq_zero hqa]
    omega
  by_cases hqder : q.derivative = 0
  · rw [hqder, mul_zero, sub_zero]
    exact h1
  · have h2 : rootMultiplicity a (p * q.derivative) =
        rootMultiplicity a p + rootMultiplicity a q.derivative :=
      rootMultiplicity_mul (mul_ne_zero hp hqder)
    have h2' : rootMultiplicity a (-(p * q.derivative)) =
        rootMultiplicity a p + rootMultiplicity a q.derivative := by
      rw [rootMultiplicity_neg_poly, h2]
    have hN : p.derivative * q - p * q.derivative =
        p.derivative * q + -(p * q.derivative) := by ring
    rw [hN]
    have hlt : rootMultiplicity a (p.derivative * q) <
        rootMultiplicity a (-(p * q.derivative)) := by
      rw [h1, h2']
      have := (rootMultiplicity_pos hp).2 ha
      omega
    rw [rootMultiplicity_add_eq_left_of_lt (mul_ne_zero hp' hq) hlt, h1]

/-- 对数微分的分子：`f = p/q` 时 `η = df / (f (1 - f)) = N / D` 的 `N`。 -/
noncomputable def wronskianNum (p q : K[X]) : K[X] :=
  p.derivative * q - p * q.derivative

/-- 对数微分的分母：`D = p (q - p)`，对应 `f (1 - f)` 清分母后的形式。 -/
noncomputable def logDerivDenom (p q : K[X]) : K[X] :=
  p * (q - p)

/-- `η` 在点 `a` 的形式阶：分子重数减分母重数。 -/
noncomputable def logDerivOrder (p q : K[X]) (a : K) : ℤ :=
  (rootMultiplicity a (wronskianNum p q) : ℤ) -
    (rootMultiplicity a (logDerivDenom p q) : ℤ)

/-- `f = 0` 纤维处分母重数等于 `p` 的重数（`q - p` 在该点非零）。 -/
theorem rootMultiplicity_denom_of_root_left [CharZero K] {p q : K[X]}
    (hp : p ≠ 0) (hcop : IsCoprime p q) {a : K} (ha : p.IsRoot a) :
    rootMultiplicity a (p * (q - p)) = rootMultiplicity a p := by
  have hqa : ¬ q.IsRoot a := not_isRoot_right_of_isCoprime hcop ha
  rw [Polynomial.IsRoot.def] at hqa
  have hqp : q - p ≠ 0 := by
    intro h
    have hqp_eq : q = p := sub_eq_zero.mp h
    exact hqa (by rw [hqp_eq, Polynomial.IsRoot.def.mp ha])
  have hnot : ¬ (q - p).IsRoot a := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.IsRoot.def.mp ha, sub_zero]
    exact hqa
  rw [rootMultiplicity_mul (mul_ne_zero hp hqp),
    rootMultiplicity_eq_zero hnot, add_zero]

/-- `f = 0` 纤维处的形式阶为 `-1`：单极点，与重数无关。 -/
theorem logDerivOrder_of_root_left [CharZero K] {p q : K[X]}
    (hp : p ≠ 0) (hq : q ≠ 0) (hcop : IsCoprime p q) {a : K} (ha : p.IsRoot a) :
    logDerivOrder p q a = -1 := by
  unfold logDerivOrder
  simp only [wronskianNum, logDerivDenom]
  rw [rootMultiplicity_wronskian_of_root hp hq hcop ha,
    rootMultiplicity_denom_of_root_left hp hcop ha]
  have he : 0 < rootMultiplicity a p := (rootMultiplicity_pos hp).2 ha
  omega

/-- 若 `a` 是 `q - p` 的根，则它不是 `p` 的根（否则与互素矛盾）。 -/
theorem not_isRoot_left_of_isCoprime_of_sub {p q : K[X]} {a : K}
    (hcop : IsCoprime p q) (ha : (q - p).IsRoot a) : ¬ p.IsRoot a := by
  intro hpr
  apply not_isRoot_right_of_isCoprime hcop hpr
  rw [Polynomial.IsRoot.def]
  have h := Polynomial.IsRoot.def.mp ha
  rw [Polynomial.eval_sub] at h
  rw [Polynomial.IsRoot.def.mp hpr, sub_zero] at h
  exact h

/-- 对数微分在 `f = 1` 纤维处的分子重数。

把 `N = p' q - p q'` 改写成 `p (p' - q') + p' (q - p)`。第二项重数为
`e' - 1`（`e'` 是 `q - p` 在 `a` 的重数，来自导数的重数下降），第一项重数至少
为 `e'`，故差取较小者。 -/
theorem rootMultiplicity_wronskian_of_one [CharZero K] {p q : K[X]}
    (hp : p ≠ 0) (hcop : IsCoprime p q) {a : K}
    (hqp : q - p ≠ 0) (ha : (q - p).IsRoot a) :
    rootMultiplicity a (p.derivative * q - p * q.derivative) =
      rootMultiplicity a (q - p) - 1 := by
  have hpa : ¬ p.IsRoot a := not_isRoot_left_of_isCoprime_of_sub hcop ha
  have hpa_val : p.eval a ≠ 0 := by
    have h := hpa
    rwa [Polynomial.IsRoot.def] at h
  have hpq_ne : p - q ≠ 0 := by
    rw [show p - q = -(q - p) by ring]
    exact neg_ne_zero.mpr hqp
  have hpq_root : (p - q).IsRoot a := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_sub]
    have h : (q - p).eval a = 0 := Polynomial.IsRoot.def.mp ha
    rw [Polynomial.eval_sub] at h
    rw [show p.eval a - q.eval a = -(q.eval a - p.eval a) by ring, h, neg_zero]
  have hder : rootMultiplicity a (p.derivative - q.derivative) =
      rootMultiplicity a (q - p) - 1 := by
    have h := Polynomial.derivative_rootMultiplicity_of_root (p := p - q) hpq_root
    rw [Polynomial.derivative_sub] at h
    have hneg : rootMultiplicity a (p - q) = rootMultiplicity a (q - p) := by
      rw [show p - q = -(q - p) by ring]
      exact rootMultiplicity_neg_poly (q - p) a
    rwa [hneg] at h
  by_cases hpder : p.derivative = 0
  · have hpC : p = Polynomial.C (p.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.derivative_eq_zero.mp hpder)
    have hc : p.coeff 0 ≠ 0 := by
      intro hc0
      apply hpa_val
      rw [hpC, hc0, Polynomial.C_0]
      exact Polynomial.eval_zero
    have hN : p.derivative * q - p * q.derivative = -(p * q.derivative) := by
      rw [hpder]; ring
    have hqeq : q.derivative = -(p.derivative - q.derivative) := by
      rw [hpder]; ring
    have hmul : rootMultiplicity a (p * q.derivative) = rootMultiplicity a q.derivative := by
      rw [hpC, rootMultiplicity_C_mul hc]
    rw [hN, rootMultiplicity_neg_poly, hmul, hqeq, rootMultiplicity_neg_poly]
    exact hder
  · have hp1 : p.derivative * (q - p) ≠ 0 := mul_ne_zero hpder hqp
    have hder_ne : p.derivative - q.derivative ≠ 0 := by
      have h := derivative_ne_zero_of_isRoot hpq_ne hpq_root
      rwa [Polynomial.derivative_sub] at h
    have hp2 : p * (p.derivative - q.derivative) ≠ 0 := mul_ne_zero hp hder_ne
    have h1 : rootMultiplicity a (p.derivative * (q - p)) =
        rootMultiplicity a p.derivative + rootMultiplicity a (q - p) :=
      rootMultiplicity_mul hp1
    have h2 : rootMultiplicity a (p * (p.derivative - q.derivative)) =
        rootMultiplicity a (p.derivative - q.derivative) := by
      rw [rootMultiplicity_mul hp2, rootMultiplicity_eq_zero hpa, zero_add]
    have hN : p.derivative * q - p * q.derivative =
        p * (p.derivative - q.derivative) + p.derivative * (q - p) := by ring
    rw [hN]
    have hlt : rootMultiplicity a (p * (p.derivative - q.derivative)) <
        rootMultiplicity a (p.derivative * (q - p)) := by
      rw [h2, h1, hder]
      have := (rootMultiplicity_pos hqp).2 ha
      omega
    rw [rootMultiplicity_add_eq_left_of_lt hp2 hlt, h2, hder]

/-- `f = 1` 纤维处分母重数等于 `q - p` 的重数（`p` 在该点非零）。 -/
theorem rootMultiplicity_denom_of_one [CharZero K] {p q : K[X]}
    (hp : p ≠ 0) (hcop : IsCoprime p q) {a : K}
    (hqp : q - p ≠ 0) (ha : (q - p).IsRoot a) :
    rootMultiplicity a (p * (q - p)) = rootMultiplicity a (q - p) := by
  have hpa : ¬ p.IsRoot a := not_isRoot_left_of_isCoprime_of_sub hcop ha
  rw [rootMultiplicity_mul (mul_ne_zero hp hqp), rootMultiplicity_eq_zero hpa, zero_add]

/-- `f = 1` 纤维处的形式阶为 `-1`：单极点，与重数无关。 -/
theorem logDerivOrder_of_one [CharZero K] {p q : K[X]}
    (hp : p ≠ 0) (hcop : IsCoprime p q) {a : K}
    (hqp : q - p ≠ 0) (ha : (q - p).IsRoot a) :
    logDerivOrder p q a = -1 := by
  unfold logDerivOrder
  simp only [wronskianNum, logDerivDenom]
  rw [rootMultiplicity_wronskian_of_one hp hcop hqp ha,
    rootMultiplicity_denom_of_one hp hcop hqp ha]
  have he : 0 < rootMultiplicity a (q - p) := (rootMultiplicity_pos hqp).2 ha
  omega

/-- 对数微分在 `f = ∞` 纤维（极点）处的分子重数。

`a` 是 `q` 的根，`p` 在 `a` 非零。`p' q` 贡献 `e`，`p q'` 贡献 `e - 1`，
故差取较小者为 `e - 1`。 -/
theorem rootMultiplicity_wronskian_of_pole [CharZero K] {p q : K[X]}
    (hp : p ≠ 0) (hq : q ≠ 0) (hcop : IsCoprime p q) {a : K} (ha : q.IsRoot a) :
    rootMultiplicity a (p.derivative * q - p * q.derivative) =
      rootMultiplicity a q - 1 := by
  have hpa : ¬ p.IsRoot a := not_isRoot_right_of_isCoprime hcop.symm ha
  have hpa_val : p.eval a ≠ 0 := by
    have h := hpa
    rwa [Polynomial.IsRoot.def] at h
  have hq' : q.derivative ≠ 0 := derivative_ne_zero_of_isRoot hq ha
  have hder : rootMultiplicity a q.derivative = rootMultiplicity a q - 1 :=
    Polynomial.derivative_rootMultiplicity_of_root ha
  by_cases hpder : p.derivative = 0
  · have hpC : p = Polynomial.C (p.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.derivative_eq_zero.mp hpder)
    have hc : p.coeff 0 ≠ 0 := by
      intro hc0
      apply hpa_val
      rw [hpC, hc0, Polynomial.C_0]
      exact Polynomial.eval_zero
    have hN : p.derivative * q - p * q.derivative = -(p * q.derivative) := by
      rw [hpder]; ring
    have hmul : rootMultiplicity a (p * q.derivative) = rootMultiplicity a q.derivative := by
      rw [hpC, rootMultiplicity_C_mul hc]
    rw [hN, rootMultiplicity_neg_poly, hmul, hder]
  · have hp1 : p.derivative * q ≠ 0 := mul_ne_zero hpder hq
    have hp2 : p * q.derivative ≠ 0 := mul_ne_zero hp hq'
    have h1 : rootMultiplicity a (p.derivative * q) =
        rootMultiplicity a p.derivative + rootMultiplicity a q := rootMultiplicity_mul hp1
    have h2 : rootMultiplicity a (p * q.derivative) = rootMultiplicity a q.derivative := by
      rw [rootMultiplicity_mul hp2, rootMultiplicity_eq_zero hpa, zero_add]
    have h2' : rootMultiplicity a (-(p * q.derivative)) = rootMultiplicity a q.derivative := by
      rw [rootMultiplicity_neg_poly, h2]
    have hN : p.derivative * q - p * q.derivative =
        -(p * q.derivative) + p.derivative * q := by ring
    rw [hN]
    have hlt : rootMultiplicity a (-(p * q.derivative)) <
        rootMultiplicity a (p.derivative * q) := by
      rw [h2', h1, hder]
      have := (rootMultiplicity_pos hq).2 ha
      omega
    rw [rootMultiplicity_add_eq_left_of_lt (neg_ne_zero.mpr hp2) hlt, h2', hder]

/-- `f = ∞` 纤维处分母重数为 `0`：极点处 `p` 与 `q - p` 都非零。 -/
theorem rootMultiplicity_denom_of_pole [CharZero K] {p q : K[X]}
    (hp : p ≠ 0) (hq : q ≠ 0) (hcop : IsCoprime p q) {a : K} (ha : q.IsRoot a) :
    rootMultiplicity a (p * (q - p)) = 0 := by
  have hpa : ¬ p.IsRoot a := not_isRoot_right_of_isCoprime hcop.symm ha
  have hpa_val : p.eval a ≠ 0 := by
    have h := hpa
    rwa [Polynomial.IsRoot.def] at h
  have hqmv : (q - p).eval a ≠ 0 := by
    rw [Polynomial.eval_sub, Polynomial.IsRoot.def.mp ha, zero_sub]
    exact neg_ne_zero.mpr hpa_val
  have hDroot : ¬ (p * (q - p)).IsRoot a := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_mul]
    exact mul_ne_zero hpa_val hqmv
  exact rootMultiplicity_eq_zero hDroot

/-- `f = ∞` 纤维（`e` 重极点）处的形式阶为 `e - 1`：零点，不是极点。 -/
theorem logDerivOrder_of_pole [CharZero K] {p q : K[X]}
    (hp : p ≠ 0) (hq : q ≠ 0) (hcop : IsCoprime p q) {a : K} (ha : q.IsRoot a) :
    logDerivOrder p q a = (rootMultiplicity a q : ℤ) - 1 := by
  unfold logDerivOrder
  simp only [wronskianNum, logDerivDenom]
  rw [rootMultiplicity_wronskian_of_pole hp hq hcop ha,
    rootMultiplicity_denom_of_pole hp hq hcop ha]
  have he : 0 < rootMultiplicity a q := (rootMultiplicity_pos hq).2 ha
  simp only [Nat.cast_zero, sub_zero]
  omega

/-! ## 有限纤维重数求和

在代数闭常数域上，分母 `q` 分裂，故 `∑_a mult_a q = deg q`。
这是把三个局部阶合并为 `H - |S|` 的第一步。
-/

/-- 代数闭域上分裂多项式：`∑_{a ∈ roots} mult_a p = natDegree p`。 -/
theorem sum_rootMultiplicity_eq_natDegree [IsAlgClosed K] {p : K[X]} :
    p.roots.toFinset.sum (fun a => rootMultiplicity a p) = p.natDegree := by
  rw [(IsAlgClosed.splits p).natDegree_eq_card_roots]
  have h : p.roots.toFinset.sum (fun a => rootMultiplicity a p) =
      p.roots.toFinset.sum (fun a => p.roots.count a) := by
    refine Finset.sum_congr rfl (fun a _ => ?_)
    exact (Polynomial.count_roots p).symm
  rw [h]
  exact Multiset.toFinset_sum_count_eq p.roots

/-- 互素的 `p, q` 根集不交。 -/
theorem roots_disjoint_of_isCoprime {p q : K[X]}
    (hp : p ≠ 0) (hq : q ≠ 0) (hcop : IsCoprime p q) :
    Disjoint p.roots.toFinset q.roots.toFinset := by
  rw [Finset.disjoint_left]
  intro a ha hb
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hp] at ha
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hq] at hb
  exact not_isRoot_right_of_isCoprime hcop ha hb

/-- `p` 与 `q - p` 的根集不交（`p, q` 互素）。 -/
theorem roots_disjoint_sub_left {p q : K[X]}
    (hp : p ≠ 0) (hqp : q - p ≠ 0) (hcop : IsCoprime p q) :
    Disjoint p.roots.toFinset (q - p).roots.toFinset := by
  rw [Finset.disjoint_left]
  intro a ha hb
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hp] at ha
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hqp] at hb
  refine not_isRoot_right_of_isCoprime hcop ha ?_
  rw [Polynomial.IsRoot.def]
  rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.IsRoot.def.mp ha,
    sub_zero] at hb
  exact hb

/-- `q` 与 `q - p` 的根集不交（`p, q` 互素）。 -/
theorem roots_disjoint_sub_right {p q : K[X]}
    (hq : q ≠ 0) (hqp : q - p ≠ 0) (hcop : IsCoprime p q) :
    Disjoint q.roots.toFinset (q - p).roots.toFinset := by
  rw [Finset.disjoint_left]
  intro a ha hb
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hq] at ha
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hqp] at hb
  refine not_isRoot_right_of_isCoprime hcop ?_ ha
  rw [Polynomial.IsRoot.def]
  rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.IsRoot.def.mp ha,
    zero_sub, neg_eq_zero] at hb
  exact hb

/-- 三个有限纤维（`f = 0`、`f = 1`、`f = ∞` 的有限部分）的并。 -/
noncomputable def finiteFiberSet (p q : K[X]) : Finset K :=
  p.roots.toFinset ∪ q.roots.toFinset ∪ (q - p).roots.toFinset

/-- `f = 0` 纤维上的阶和：每点 `-1`。 -/
theorem sum_order_roots_p [IsAlgClosed K] [CharZero K] {p q : K[X]}
    (hp : p ≠ 0) (hq : q ≠ 0) (hcop : IsCoprime p q) :
    p.roots.toFinset.sum (fun a => logDerivOrder p q a) =
      -((p.roots.toFinset.card : ℤ)) := by
  have key : ∀ a ∈ p.roots.toFinset, logDerivOrder p q a = (-1 : ℤ) := by
    intro a ha
    exact logDerivOrder_of_root_left hp hq hcop
      ((Polynomial.mem_roots hp).mp (Multiset.mem_toFinset.mp ha))
  rw [Finset.sum_congr rfl key, Finset.sum_const]
  simp

/-- `f = 1` 纤维上的阶和：每点 `-1`。 -/
theorem sum_order_roots_sub [IsAlgClosed K] [CharZero K] {p q : K[X]}
    (hp : p ≠ 0) (hcop : IsCoprime p q) (hqp : q - p ≠ 0) :
    (q - p).roots.toFinset.sum (fun a => logDerivOrder p q a) =
      -(((q - p).roots.toFinset.card : ℤ)) := by
  have key : ∀ a ∈ (q - p).roots.toFinset, logDerivOrder p q a = (-1 : ℤ) := by
    intro a ha
    exact logDerivOrder_of_one hp hcop hqp
      ((Polynomial.mem_roots hqp).mp (Multiset.mem_toFinset.mp ha))
  rw [Finset.sum_congr rfl key, Finset.sum_const]
  simp

/-- `f = ∞` 纤维（有限极点）上的阶和：`deg q - 极点数`。 -/
theorem sum_order_roots_q [IsAlgClosed K] [CharZero K] {p q : K[X]}
    (hp : p ≠ 0) (hq : q ≠ 0) (hcop : IsCoprime p q) :
    q.roots.toFinset.sum (fun a => logDerivOrder p q a) =
      (q.natDegree : ℤ) - ((q.roots.toFinset.card : ℤ)) := by
  have key : ∀ a ∈ q.roots.toFinset, logDerivOrder p q a =
      ((rootMultiplicity a q : ℤ) - 1) := by
    intro a ha
    exact logDerivOrder_of_pole hp hq hcop
      ((Polynomial.mem_roots hq).mp (Multiset.mem_toFinset.mp ha))
  rw [Finset.sum_congr rfl key, Finset.sum_sub_distrib, ← Nat.cast_sum,
    sum_rootMultiplicity_eq_natDegree, Finset.sum_const, nsmul_one]

/-- 三个有限纤维的阶和合并：`∑ ord = deg q - |S|`（`S` 为有限纤维点集）。 -/
theorem sum_logDerivOrder_finite [IsAlgClosed K] [CharZero K] {p q : K[X]}
    (hp : p ≠ 0) (hq : q ≠ 0) (hcop : IsCoprime p q) (hqp : q - p ≠ 0) :
    (finiteFiberSet p q).sum (fun a => logDerivOrder p q a) =
      (q.natDegree : ℤ) - ((finiteFiberSet p q).card : ℤ) := by
  have hd1 : Disjoint p.roots.toFinset q.roots.toFinset := roots_disjoint_of_isCoprime hp hq hcop
  have hd2 : Disjoint p.roots.toFinset (q - p).roots.toFinset :=
    roots_disjoint_sub_left hp hqp hcop
  have hd3 : Disjoint q.roots.toFinset (q - p).roots.toFinset :=
    roots_disjoint_sub_right hq hqp hcop
  have hd12 : Disjoint (p.roots.toFinset ∪ q.roots.toFinset) (q - p).roots.toFinset :=
    Finset.disjoint_union_left.mpr ⟨hd2, hd3⟩
  unfold finiteFiberSet
  rw [Finset.sum_union hd12, Finset.sum_union hd1,
    sum_order_roots_p hp hq hcop, sum_order_roots_q hp hq hcop,
    sum_order_roots_sub hp hcop hqp,
    Finset.card_union_of_disjoint hd12, Finset.card_union_of_disjoint hd1]
  push_cast
  ring

/-! ## 全局次数：`∑ ord = deg N - deg D`

把求和从 `S_fin` 扩到分子分母的全部根集。由于 `η = N/D`，在每个根点的阶是
「`N` 的重数减 `D` 的重数」，于是总和等于 `deg N - deg D`，把 `η` 的局部阶与
纯多项式次数接起来（`P¹` 上再加 `dt` 的 `-2` 即得总阶 `-2`）。
-/

/-- 分子分母根集的并。 -/
noncomputable def allFiberSet (p q : K[X]) : Finset K :=
  (wronskianNum p q).roots.toFinset ∪ (logDerivDenom p q).roots.toFinset

/-- 若 `N` 的根集含于 `S`，则在 `S` 上对 `N` 的根重数求和仍等于 `deg N`
（`S` 中非 `N` 根的点贡献 `0`）。 -/
theorem sum_rootMultiplicity_of_subset [IsAlgClosed K] {N : K[X]} {S : Finset K}
    (hsub : N.roots.toFinset ⊆ S) :
    S.sum (fun a => rootMultiplicity a N) = N.natDegree := by
  rw [← sum_rootMultiplicity_eq_natDegree (p := N)]
  refine (Finset.sum_subset hsub (fun a _ ha => ?_)).symm
  by_cases hN : N = 0
  · subst hN; simp
  · exact rootMultiplicity_eq_zero (fun hr =>
      ha ((Multiset.mem_toFinset).mpr ((Polynomial.mem_roots hN).mpr hr)))

/-- 全根集上的阶和等于 `deg N - deg D`。 -/
theorem sum_logDerivOrder_allFiber [IsAlgClosed K] {p q : K[X]} :
    (allFiberSet p q).sum (fun a => logDerivOrder p q a) =
      ((wronskianNum p q).natDegree : ℤ) - ((logDerivDenom p q).natDegree : ℤ) := by
  have hN : (wronskianNum p q).roots.toFinset ⊆ allFiberSet p q := by
    rw [allFiberSet]; exact Finset.subset_union_left
  have hD : (logDerivDenom p q).roots.toFinset ⊆ allFiberSet p q := by
    rw [allFiberSet]; exact Finset.subset_union_right
  have eN := sum_rootMultiplicity_of_subset (N := wronskianNum p q) hN
  have eD := sum_rootMultiplicity_of_subset (N := logDerivDenom p q) hD
  simp only [logDerivOrder]
  rw [Finset.sum_sub_distrib]
  congr 1
  · rw [← Nat.cast_sum, eN]
  · rw [← Nat.cast_sum, eD]

/-! ## `deg N - deg D <= -1`

关键恒等式 `N(p,q) = N(p,q-p)`（Wronskian 只看 `q` 常数项方向的差），
使 `deg N` 的上界与 `deg D = deg p + deg(q-p)` 精确抵消。
-/

/-- `wronskianNum` 是 mathlib Wronskian 的相反数。 -/
theorem wronskianNum_eq_neg_wronskian (p q : K[X]) :
    wronskianNum p q = - Polynomial.wronskian p q := by
  unfold wronskianNum Polynomial.wronskian
  ring

/-- `wronskianNum` 的次数严格小于两多项式次数之和。 -/
theorem wronskianNum_natDegree_lt {p q : K[X]} (hw : wronskianNum p q ≠ 0) :
    (wronskianNum p q).natDegree < p.natDegree + q.natDegree := by
  have hw' : Polynomial.wronskian p q ≠ 0 := by
    rw [wronskianNum_eq_neg_wronskian] at hw
    exact neg_ne_zero.mp hw
  rw [wronskianNum_eq_neg_wronskian, Polynomial.natDegree_neg]
  exact polynomial_natDegree_wronskian_lt_add hw'

/-- `deg N + 1 <= deg D`：把 `q` 换成 `q - p` 后 Wronskian 次数与分母次数对齐。 -/
theorem wronskianNum_natDegree_add_one_le_denom {p q : K[X]}
    (hp : p ≠ 0) (hqp : q - p ≠ 0) (hN : wronskianNum p q ≠ 0) :
    (wronskianNum p q).natDegree + 1 ≤ (logDerivDenom p q).natDegree := by
  have heq : wronskianNum p q = wronskianNum p (q - p) := by
    unfold wronskianNum
    rw [Polynomial.derivative_sub]
    ring
  have hN' : wronskianNum p (q - p) ≠ 0 := by rw [← heq]; exact hN
  have hW : (wronskianNum p q).natDegree < p.natDegree + (q - p).natDegree := by
    rw [heq]; exact wronskianNum_natDegree_lt hN'
  rw [logDerivDenom, Polynomial.natDegree_mul hp hqp]
  omega

/-- 整数形式：`deg N - deg D <= -1`。 -/
theorem wronskianNum_natDegree_sub_denom_le_neg_one {p q : K[X]}
    (hp : p ≠ 0) (hqp : q - p ≠ 0) (hN : wronskianNum p q ≠ 0) :
    ((wronskianNum p q).natDegree : ℤ) - ((logDerivDenom p q).natDegree : ℤ) ≤ -1 := by
  have h := wronskianNum_natDegree_add_one_le_denom hp hqp hN
  omega

/-! ## 点态非负/归零与最终下界 -/

/-- 若 `a` 不属于全根集，则 `η` 在 `a` 的阶为 `0`（分子分母都非零）。 -/
theorem logDerivOrder_eq_zero_of_not_mem_allFiber {p q : K[X]}
    (hp : p ≠ 0) (hqp : q - p ≠ 0) (hN : wronskianNum p q ≠ 0)
    {a : K} (ha : a ∉ allFiberSet p q) : logDerivOrder p q a = 0 := by
  have hD : logDerivDenom p q ≠ 0 := mul_ne_zero hp hqp
  have hNa : ¬ (wronskianNum p q).IsRoot a := fun hr => ha (by
    rw [allFiberSet]
    exact Finset.mem_union.mpr
      (Or.inl ((Multiset.mem_toFinset).mpr ((Polynomial.mem_roots hN).mpr hr))))
  have hDa : ¬ (logDerivDenom p q).IsRoot a := fun hr => ha (by
    rw [allFiberSet]
    exact Finset.mem_union.mpr
      (Or.inr ((Multiset.mem_toFinset).mpr ((Polynomial.mem_roots hD).mpr hr))))
  unfold logDerivOrder
  rw [rootMultiplicity_eq_zero hNa, rootMultiplicity_eq_zero hDa]
  simp

/-- 若 `a` 在全根集但不在 `S_fin`，则它不在 `D` 的根上，故阶非负。 -/
theorem logDerivOrder_nonneg_of_mem_allFiber [CharZero K] {p q : K[X]}
    (hp : p ≠ 0) (hqp : q - p ≠ 0)
    {a : K} (ha : a ∈ allFiberSet p q) (haS : a ∉ finiteFiberSet p q) :
    0 ≤ logDerivOrder p q a := by
  have hsubP : p.roots.toFinset ⊆ finiteFiberSet p q := by
    rw [finiteFiberSet]
    exact Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left
  have hsubQ : (q - p).roots.toFinset ⊆ finiteFiberSet p q := by
    rw [finiteFiberSet]
    exact Finset.subset_union_right
  have hpa : ¬ p.IsRoot a := fun hr =>
    haS (hsubP ((Multiset.mem_toFinset).mpr ((Polynomial.mem_roots hp).mpr hr)))
  have hqpa : ¬ (q - p).IsRoot a := fun hr =>
    haS (hsubQ ((Multiset.mem_toFinset).mpr ((Polynomial.mem_roots hqp).mpr hr)))
  have hDa : ¬ (logDerivDenom p q).IsRoot a := by
    rw [logDerivDenom, Polynomial.IsRoot.def, Polynomial.eval_mul]
    rw [Polynomial.IsRoot.def] at hpa hqpa
    exact mul_ne_zero hpa hqpa
  unfold logDerivOrder
  rw [rootMultiplicity_eq_zero hDa, Nat.cast_zero, sub_zero]
  exact_mod_cast Nat.zero_le _

/-- 有限纤维点数下界：`deg q + 1 ≤ |S_fin|`（`W ≠ 0` 时）。 -/
theorem fiber_card_ge_natDegree_add_one [IsAlgClosed K] [CharZero K] {p q : K[X]}
    (hp : p ≠ 0) (hq : q ≠ 0) (hcop : IsCoprime p q) (hqp : q - p ≠ 0)
    (hN : wronskianNum p q ≠ 0) :
    q.natDegree + 1 ≤ (finiteFiberSet p q).card := by
  have hfin := sum_logDerivOrder_finite (p := p) (q := q) hp hq hcop hqp
  have hall := sum_logDerivOrder_allFiber (p := p) (q := q)
  have hdeg := wronskianNum_natDegree_sub_denom_le_neg_one hp hqp hN
  set U := finiteFiberSet p q ∪ allFiberSet p q with hU
  have hsubS : finiteFiberSet p q ⊆ U := Finset.subset_union_left
  have hsubA : allFiberSet p q ⊆ U := Finset.subset_union_right
  have hB' : 0 ≤ (U \ finiteFiberSet p q).sum (fun a => logDerivOrder p q a) := by
    apply Finset.sum_nonneg
    intro a ha
    rw [Finset.mem_sdiff, hU, Finset.mem_union] at ha
    rcases ha.1 with hS | hA
    · exact absurd hS ha.2
    · exact logDerivOrder_nonneg_of_mem_allFiber hp hqp hA ha.2
  have hA' : (U \ allFiberSet p q).sum (fun a => logDerivOrder p q a) = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    rw [Finset.mem_sdiff, hU, Finset.mem_union] at ha
    exact logDerivOrder_eq_zero_of_not_mem_allFiber hp hqp hN ha.2
  have key1 := Finset.sum_sdiff hsubS (f := fun a => logDerivOrder p q a)
  have key2 := Finset.sum_sdiff hsubA (f := fun a => logDerivOrder p q a)
  have hleU : (finiteFiberSet p q).sum (fun a => logDerivOrder p q a) ≤
      U.sum (fun a => logDerivOrder p q a) := by
    rw [← key1]
    exact le_add_of_nonneg_left hB'
  have hUeq : U.sum (fun a => logDerivOrder p q a) =
      (allFiberSet p q).sum (fun a => logDerivOrder p q a) := by
    rw [← key2, hA', zero_add]
  have hcmp := hleU.trans (le_of_eq hUeq)
  rw [hfin, hall] at hcmp
  have hbound : (q.natDegree : ℤ) - ((finiteFiberSet p q).card : ℤ) ≤ -1 :=
    le_trans hcmp hdeg
  omega

/-! ## 无穷远点与 `max` 下界

`f` 与 `1/f` 两个方向各给一个下界 `deg + 1`，取 `max` 即得
`max(deg p, deg q) + 1 ≤ |S_fin|`；再把「`∞` 是极点」的指示量补上。
-/

/-- 取负不改变根集。 -/
theorem roots_toFinset_neg (r : K[X]) :
    (-r).roots.toFinset = r.roots.toFinset := by
  apply Finset.ext
  intro a
  simp only [Multiset.mem_toFinset, Polynomial.mem_roots']
  constructor
  · rintro ⟨h, hr⟩
    refine ⟨neg_ne_zero.mp h, ?_⟩
    rw [Polynomial.IsRoot.def, Polynomial.eval_neg, neg_eq_zero] at hr
    exact hr
  · rintro ⟨h, hr⟩
    refine ⟨neg_ne_zero.mpr h, ?_⟩
    rw [Polynomial.IsRoot.def, Polynomial.eval_neg, Polynomial.IsRoot.def.mp hr, neg_zero]

/-- `f` 与 `1/f` 的有限纤维点集相同。 -/
theorem finiteFiberSet_comm (p q : K[X]) : finiteFiberSet p q = finiteFiberSet q p := by
  have hneg : p - q = -(q - p) := by ring
  unfold finiteFiberSet
  rw [hneg, roots_toFinset_neg]
  ac_rfl

/-- `max(deg p, deg q) + 1 ≤ |S_fin|`。 -/
theorem fiber_card_ge_max_add_one [IsAlgClosed K] [CharZero K] {p q : K[X]}
    (hp : p ≠ 0) (hq : q ≠ 0) (hcop : IsCoprime p q)
    (hqp : q - p ≠ 0) (hN : wronskianNum p q ≠ 0) (hN' : wronskianNum q p ≠ 0) :
    max p.natDegree q.natDegree + 1 ≤ (finiteFiberSet p q).card := by
  have hpq : p - q ≠ 0 := by
    rw [show p - q = -(q - p) by ring]
    exact neg_ne_zero.mpr hqp
  by_cases hle : q.natDegree ≤ p.natDegree
  · have hmax : max p.natDegree q.natDegree = p.natDegree :=
      le_antisymm (Nat.max_le.mpr ⟨le_rfl, hle⟩) (le_max_left _ _)
    have h := fiber_card_ge_natDegree_add_one (p := q) (q := p) hq hp hcop.symm hpq hN'
    rw [← finiteFiberSet_comm] at h
    rwa [hmax]
  · push Not at hle
    have hmax : max p.natDegree q.natDegree = q.natDegree :=
      le_antisymm (Nat.max_le.mpr ⟨le_of_lt hle, le_rfl⟩) (le_max_right _ _)
    have h := fiber_card_ge_natDegree_add_one hp hq hcop hqp hN
    rwa [hmax]

/-- 含无穷远点的纤维点数：`∞` 是极点（`deg p > deg q`）时多一个点。 -/
noncomputable def fiberCardWithInfinity (p q : K[X]) : ℕ :=
  (finiteFiberSet p q).card + if p.natDegree > q.natDegree then 1 else 0

/-- 含无穷远点的下界：`max(deg p, deg q) + 1 + [∞ 是极点] ≤ |S|`。 -/
theorem fiber_card_with_infinity_ge [IsAlgClosed K] [CharZero K] {p q : K[X]}
    (hp : p ≠ 0) (hq : q ≠ 0) (hcop : IsCoprime p q)
    (hqp : q - p ≠ 0) (hN : wronskianNum p q ≠ 0) (hN' : wronskianNum q p ≠ 0) :
    max p.natDegree q.natDegree + 1 + (if p.natDegree > q.natDegree then 1 else 0) ≤
      fiberCardWithInfinity p q := by
  unfold fiberCardWithInfinity
  have h := fiber_card_ge_max_add_one hp hq hcop hqp hN hN'
  by_cases hc : p.natDegree > q.natDegree <;>
    simp only [hc, if_true, if_false] <;> omega

end FormalDerivative
