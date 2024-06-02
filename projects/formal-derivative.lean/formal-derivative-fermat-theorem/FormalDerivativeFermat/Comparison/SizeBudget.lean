import FormalDerivativeFermat.Problem.Statements
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Coprime.Basic

/-!
# 函数域尺寸预算：局部幂重数界（`k(t)` 版）

设 `u = p/q`、`v = r/s` 是 `k(t)` 中的互素表示，且

`u^n + v^n = 1`。

记 `d = max (deg p) (deg q)` 为 `u` 的映射次数。本文件证明
`u` 与 `v` 的映射次数相等，并由此得到三个相关纤维（`f = u^n` 的零点、
极点与 `f = 1` 的零点，有限点部分）的总点数不超过 `3d`。

结合极点计数语言中的 `H = n * d`（`f = u^n` 的极点总次数），这就是
局部幂重数界 `|S_fin| ≤ 3H/n` 的有理函数版本：

* 每个相关重数都是 `n` 的倍数，因为分母分别来自 `q^n`、`s^n`；
* 每个纤维的总重数都是 `H`，因此每个纤维至多有 `H/n = d` 个不同点。

无穷远点与整体微分界 `H ≤ |S| + 2g - 2` 不在本文件中；`k(t)` 属零，
该界及其矛盾由后续文件处理。
-/

namespace FormalDerivative

open Polynomial
open scoped RatFunc

variable {K : Type*} [Field K]

/-- `p/q` 的映射次数：分子与分母次数的最大值。 -/
def ratFuncMapDegree (p q : K[X]) : ℕ :=
  max p.natDegree q.natDegree

/-- 清分母后的费马恒等式：`p^n * s^n + r^n * q^n = q^n * s^n`。 -/
theorem fermat_polynomial_identity
    {p q r s : K[X]} {n : ℕ}
    (hq : q ≠ 0) (hs : s ≠ 0)
    (h : (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) ^ n +
        (algebraMap K[X] (RatFunc K) r / algebraMap K[X] (RatFunc K) s) ^ n = 1) :
    p ^ n * s ^ n + r ^ n * q ^ n = q ^ n * s ^ n := by
  have hq' : algebraMap K[X] (RatFunc K) q ≠ 0 := RatFunc.algebraMap_ne_zero hq
  have hs' : algebraMap K[X] (RatFunc K) s ≠ 0 := RatFunc.algebraMap_ne_zero hs
  have hq0 : (algebraMap K[X] (RatFunc K) q) ^ n ≠ 0 := pow_ne_zero n hq'
  have hs0 : (algebraMap K[X] (RatFunc K) s) ^ n ≠ 0 := pow_ne_zero n hs'
  have h' : (algebraMap K[X] (RatFunc K) p) ^ n /
        (algebraMap K[X] (RatFunc K) q) ^ n +
      (algebraMap K[X] (RatFunc K) r) ^ n /
        (algebraMap K[X] (RatFunc K) s) ^ n = 1 := by
    simpa [div_pow] using h
  field_simp [hq0, hs0] at h'
  apply RatFunc.algebraMap_injective (K := K)
  simpa only [map_add, map_mul, map_pow,
    mul_comm ((algebraMap K[X] (RatFunc K)) r ^ n) ((algebraMap K[X] (RatFunc K)) q ^ n)]
    using h'

/-- 费马方程迫使分母次数相等：`deg q = deg s`。 -/
theorem natDegree_eq_of_ratFunc_fermat
    {p q r s : K[X]} {n : ℕ}
    (hq : q ≠ 0) (hs : s ≠ 0)
    (hcop_pq : IsCoprime p q) (hcop_rs : IsCoprime r s)
    (hn : 0 < n)
    (h : (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) ^ n +
        (algebraMap K[X] (RatFunc K) r / algebraMap K[X] (RatFunc K) s) ^ n = 1) :
    q.natDegree = s.natDegree := by
  have hid := fermat_polynomial_identity hq hs h
  -- `s^n ∣ q^n` 与 `q^n ∣ s^n`
  have hs_dvd : s ^ n ∣ q ^ n := by
    have hdvd : s ^ n ∣ r ^ n * q ^ n :=
      ⟨q ^ n - p ^ n, by linear_combination hid⟩
    exact (hcop_rs.pow).symm.dvd_of_dvd_mul_left hdvd
  have hq_dvd : q ^ n ∣ s ^ n := by
    have hdvd : q ^ n ∣ p ^ n * s ^ n :=
      ⟨s ^ n - r ^ n, by linear_combination hid⟩
    exact (hcop_pq.pow).symm.dvd_of_dvd_mul_left hdvd
  have hle1 : s.natDegree ≤ q.natDegree := by
    have h := Polynomial.natDegree_le_of_dvd hs_dvd (pow_ne_zero n hq)
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_pow] at h
    exact Nat.le_of_mul_le_mul_left h hn
  have hle2 : q.natDegree ≤ s.natDegree := by
    have h := Polynomial.natDegree_le_of_dvd hq_dvd (pow_ne_zero n hs)
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_pow] at h
    exact Nat.le_of_mul_le_mul_left h hn
  exact le_antisymm hle2 hle1

/-- 费马方程迫使 `u` 与 `v` 的映射次数相等。 -/
theorem ratFuncMapDegree_eq_of_fermat
    {p q r s : K[X]} {n : ℕ}
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0)
    (hcop_pq : IsCoprime p q) (hcop_rs : IsCoprime r s)
    (hn : 0 < n)
    (h : (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) ^ n +
        (algebraMap K[X] (RatFunc K) r / algebraMap K[X] (RatFunc K) s) ^ n = 1) :
    ratFuncMapDegree p q = ratFuncMapDegree r s := by
  have hid := fermat_polynomial_identity hq hs h
  have hqs := natDegree_eq_of_ratFunc_fermat hq hs hcop_pq hcop_rs hn h
  -- 三个多项式的次数
  have hA : (p ^ n * s ^ n).natDegree = n * (p.natDegree + q.natDegree) := by
    rw [Polynomial.natDegree_mul (pow_ne_zero n hp) (pow_ne_zero n hs),
      Polynomial.natDegree_pow, Polynomial.natDegree_pow, ← hqs]
    ring
  have hB : (r ^ n * q ^ n).natDegree = n * (r.natDegree + q.natDegree) := by
    rw [Polynomial.natDegree_mul (pow_ne_zero n hr) (pow_ne_zero n hq),
      Polynomial.natDegree_pow, Polynomial.natDegree_pow]
    ring
  have hC : (q ^ n * s ^ n).natDegree = n * (q.natDegree + q.natDegree) := by
    rw [Polynomial.natDegree_mul (pow_ne_zero n hq) (pow_ne_zero n hs),
      Polynomial.natDegree_pow, Polynomial.natDegree_pow, ← hqs]
    ring
  -- 按四个区间分情况
  by_cases hp_le : p.natDegree ≤ q.natDegree
  · by_cases hr_le : r.natDegree ≤ q.natDegree
    · -- 两侧都不超过 `q` 的次数，两个映射次数都等于 `q` 的次数
      simp only [ratFuncMapDegree]
      rw [Nat.max_eq_right hp_le, Nat.max_eq_right (by omega)]
      exact hqs
    · -- `r` 的次数更大，矛盾
      exfalso
      push Not at hr_le
      have hlt : (p ^ n * s ^ n).natDegree < (r ^ n * q ^ n).natDegree := by
        rw [hA, hB]
        exact (Nat.mul_lt_mul_left hn).mpr (by omega)
      have hsum := Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt
      rw [hid] at hsum
      have hnum : n * (q.natDegree + q.natDegree) = n * (r.natDegree + q.natDegree) := by
        rw [← hC, ← hB]
        exact hsum
      have := Nat.eq_of_mul_eq_mul_left hn hnum
      omega
  · push Not at hp_le
    by_cases hr_le : r.natDegree ≤ q.natDegree
    · -- `p` 的次数更大，矛盾
      exfalso
      have hlt : (r ^ n * q ^ n).natDegree < (p ^ n * s ^ n).natDegree := by
        rw [hA, hB]
        exact (Nat.mul_lt_mul_left hn).mpr (by omega)
      have hsum := Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt
      rw [hid] at hsum
      have hnum : n * (q.natDegree + q.natDegree) = n * (p.natDegree + q.natDegree) := by
        rw [← hC, ← hA]
        exact hsum
      have := Nat.eq_of_mul_eq_mul_left hn hnum
      omega
    · -- 两侧都更大：必须次数相等，否则一项占优
      push Not at hr_le
      by_cases heq : p.natDegree = r.natDegree
      · simp only [ratFuncMapDegree]
        rw [Nat.max_eq_left (le_of_lt hp_le), Nat.max_eq_left (by omega)]
        exact heq
      · exfalso
        rcases Nat.lt_or_gt_of_ne heq with hlt | hgt
        · have hlt' : (p ^ n * s ^ n).natDegree < (r ^ n * q ^ n).natDegree := by
            rw [hA, hB]
            exact (Nat.mul_lt_mul_left hn).mpr (by omega)
          have hsum := Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt'
          rw [hid] at hsum
          have hnum : n * (q.natDegree + q.natDegree) = n * (r.natDegree + q.natDegree) := by
            rw [← hC, ← hB]
            exact hsum
          have := Nat.eq_of_mul_eq_mul_left hn hnum
          omega
        · have hlt' : (r ^ n * q ^ n).natDegree < (p ^ n * s ^ n).natDegree := by
            rw [hA, hB]
            exact (Nat.mul_lt_mul_left hn).mpr (by omega)
          have hsum := Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt'
          rw [hid] at hsum
          have hnum : n * (q.natDegree + q.natDegree) = n * (p.natDegree + q.natDegree) := by
            rw [← hC, ← hA]
            exact hsum
          have := Nat.eq_of_mul_eq_mul_left hn hnum
          omega

variable [DecidableEq K]

/-- 局部幂重数界：三个相关纤维的不同点数不超过 `3 * d`，
其中 `d` 是 `u` 的映射次数。 -/
theorem ratFunc_fermat_fiber_card_le
    {p q r s : K[X]} {n : ℕ}
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0)
    (hcop_pq : IsCoprime p q) (hcop_rs : IsCoprime r s)
    (hn : 0 < n)
    (h : (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) ^ n +
        (algebraMap K[X] (RatFunc K) r / algebraMap K[X] (RatFunc K) s) ^ n = 1) :
    (p.roots.toFinset ∪ q.roots.toFinset ∪ r.roots.toFinset).card ≤
      3 * ratFuncMapDegree p q := by
  have hdeg := ratFuncMapDegree_eq_of_fermat hp hq hr hs hcop_pq hcop_rs hn h
  have hcard : (p.roots.toFinset ∪ q.roots.toFinset ∪ r.roots.toFinset).card ≤
      p.roots.toFinset.card + q.roots.toFinset.card + r.roots.toFinset.card := by
    refine (Finset.card_union_le _ _).trans ?_
    exact Nat.add_le_add_right (Finset.card_union_le _ _) _
  have hp' : p.roots.toFinset.card ≤ p.natDegree :=
    (Multiset.toFinset_card_le p.roots).trans (Polynomial.card_roots' p)
  have hq' : q.roots.toFinset.card ≤ q.natDegree :=
    (Multiset.toFinset_card_le q.roots).trans (Polynomial.card_roots' q)
  have hr' : r.roots.toFinset.card ≤ r.natDegree :=
    (Multiset.toFinset_card_le r.roots).trans (Polynomial.card_roots' r)
  have hp_le : p.natDegree ≤ ratFuncMapDegree p q := le_max_left _ _
  have hq_le : q.natDegree ≤ ratFuncMapDegree p q := le_max_right _ _
  have hr_le : r.natDegree ≤ ratFuncMapDegree p q := by
    have h' : r.natDegree ≤ ratFuncMapDegree r s := le_max_left _ _
    rwa [← hdeg] at h'
  omega

/-- 局部幂重数界（含无穷远点）：三个相关纤维的不同点数，
包括可能的无穷远点，不超过 `3 * d`。 -/
theorem ratFunc_fermat_fiber_card_with_infinity_le
    {p q r s : K[X]} {n : ℕ}
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0)
    (hcop_pq : IsCoprime p q) (hcop_rs : IsCoprime r s)
    (hn : 0 < n)
    (h : (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) ^ n +
        (algebraMap K[X] (RatFunc K) r / algebraMap K[X] (RatFunc K) s) ^ n = 1) :
    (p.roots.toFinset ∪ q.roots.toFinset ∪ r.roots.toFinset).card +
      (if p.natDegree ≠ q.natDegree ∨ r.natDegree < s.natDegree then 1 else 0) ≤
      3 * ratFuncMapDegree p q := by
  have hdeg := ratFuncMapDegree_eq_of_fermat hp hq hr hs hcop_pq hcop_rs hn h
  have hfin := ratFunc_fermat_fiber_card_le hp hq hr hs hcop_pq hcop_rs hn h
  by_cases hinf : p.natDegree ≠ q.natDegree ∨ r.natDegree < s.natDegree
  · simp only [hinf, ite_true]
    have hcard : (p.roots.toFinset ∪ q.roots.toFinset ∪ r.roots.toFinset).card ≤
        p.natDegree + q.natDegree + r.natDegree := by
      refine (Finset.card_union_le _ _).trans ?_
      refine (Nat.add_le_add_right (Finset.card_union_le _ _) _).trans ?_
      exact Nat.add_le_add
        (Nat.add_le_add
          ((Multiset.toFinset_card_le p.roots).trans (Polynomial.card_roots' p))
          ((Multiset.toFinset_card_le q.roots).trans (Polynomial.card_roots' q)))
        ((Multiset.toFinset_card_le r.roots).trans (Polynomial.card_roots' r))
    have hp_le : p.natDegree ≤ ratFuncMapDegree p q := le_max_left _ _
    have hq_le : q.natDegree ≤ ratFuncMapDegree p q := le_max_right _ _
    have hr_le : r.natDegree ≤ ratFuncMapDegree p q := by
      have h' : r.natDegree ≤ ratFuncMapDegree r s := le_max_left _ _
      rwa [← hdeg] at h'
    have hs_le : s.natDegree ≤ ratFuncMapDegree p q := by
      have h' : s.natDegree ≤ ratFuncMapDegree r s := le_max_right _ _
      rwa [← hdeg] at h'
    have hsum : p.natDegree + q.natDegree + r.natDegree + 1 ≤
        3 * ratFuncMapDegree p q := by
      rcases hinf with hpq | hrs
      · -- 分子分母次数不同，两者之和至少少 `1`
        have hpqsum : p.natDegree + q.natDegree ≤ 2 * ratFuncMapDegree p q - 1 := by
          rcases Nat.lt_or_ge p.natDegree (ratFuncMapDegree p q) with hlt | hge
          · have : p.natDegree ≤ ratFuncMapDegree p q - 1 := by omega
            omega
          · have hpeq : p.natDegree = ratFuncMapDegree p q := le_antisymm hp_le hge
            have hqlt : q.natDegree < ratFuncMapDegree p q := by
              rcases Nat.lt_or_ge q.natDegree (ratFuncMapDegree p q) with h | h
              · exact h
              · have hqeq : q.natDegree = ratFuncMapDegree p q := le_antisymm hq_le h
                exact absurd (hpeq.trans hqeq.symm) hpq
            have : q.natDegree ≤ ratFuncMapDegree p q - 1 := by omega
            omega
        omega
      · -- `r` 的次数严格更小，同样至少少 `1`
        have : r.natDegree ≤ ratFuncMapDegree p q - 1 := by omega
        omega
    omega
  · simp only [hinf, ite_false]
    exact hfin

/-- 以极点总次数 `H = n * d` 表示：`|S_fin| * n ≤ 3H`，
即 `|S_fin| ≤ 3H/n`。 -/
theorem ratFunc_fermat_fiber_card_mul_le
    {p q r s : K[X]} {n : ℕ}
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0)
    (hcop_pq : IsCoprime p q) (hcop_rs : IsCoprime r s)
    (hn : 0 < n)
    (h : (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) ^ n +
        (algebraMap K[X] (RatFunc K) r / algebraMap K[X] (RatFunc K) s) ^ n = 1) :
    (p.roots.toFinset ∪ q.roots.toFinset ∪ r.roots.toFinset).card * n ≤
      3 * (n * ratFuncMapDegree p q) := by
  have hcard := ratFunc_fermat_fiber_card_le hp hq hr hs hcop_pq hcop_rs hn h
  calc (p.roots.toFinset ∪ q.roots.toFinset ∪ r.roots.toFinset).card * n
      ≤ (3 * ratFuncMapDegree p q) * n := Nat.mul_le_mul_right n hcard
    _ = 3 * (n * ratFuncMapDegree p q) := by ring

/-- 含无穷远点的预算形式：`|S| * n ≤ 3H`，其中 `H = n * d`。 -/
theorem ratFunc_fermat_fiber_card_with_infinity_mul_le
    {p q r s : K[X]} {n : ℕ}
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0)
    (hcop_pq : IsCoprime p q) (hcop_rs : IsCoprime r s)
    (hn : 0 < n)
    (h : (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) ^ n +
        (algebraMap K[X] (RatFunc K) r / algebraMap K[X] (RatFunc K) s) ^ n = 1) :
    ((p.roots.toFinset ∪ q.roots.toFinset ∪ r.roots.toFinset).card +
        (if p.natDegree ≠ q.natDegree ∨ r.natDegree < s.natDegree then 1 else 0)) * n ≤
      3 * (n * ratFuncMapDegree p q) := by
  have hcard := ratFunc_fermat_fiber_card_with_infinity_le hp hq hr hs hcop_pq hcop_rs hn h
  calc ((p.roots.toFinset ∪ q.roots.toFinset ∪ r.roots.toFinset).card +
        (if p.natDegree ≠ q.natDegree ∨ r.natDegree < s.natDegree then 1 else 0)) * n
      ≤ (3 * ratFuncMapDegree p q) * n := Nat.mul_le_mul_right n hcard
    _ = 3 * (n * ratFuncMapDegree p q) := by ring

end FormalDerivative
