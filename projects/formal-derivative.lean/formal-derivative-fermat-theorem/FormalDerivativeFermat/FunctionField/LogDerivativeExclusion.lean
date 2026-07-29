import FormalDerivativeFermat.FunctionField.LogDerivative
import FormalDerivativeFermat.FunctionField.SizeBudget
import FormalDerivativeFermat.FunctionField.ConstantDescent

/-!
# 对数微分下界与尺寸预算的对齐

把 `LogDerivative` 的有限纤维下界应用到 `f = u^n = p^n / q^n`，
与 `SizeBudget` 的 `|S| * n ≤ 3 * n * d` 合并，闭合 `k(t)` 的排除。

关键衔接：
* `(p^n).roots = p.roots`、`(q^n).roots = q.roots`（根集对幂不变）；
* `(q^n - p^n).roots ⊆ r.roots`：由清分母恒等式 `s^n (q^n - p^n) = r^n q^n`
  与 `p, q` 互素直接赋值论证，避免对幂求互素。
-/

namespace FormalDerivative

open Polynomial

variable {K : Type*} [Field K] [DecidableEq K]

/-- 取幂不改变根集。 -/
theorem roots_toFinset_pow (p : K[X]) {n : ℕ} (hn : n ≠ 0) :
    (p ^ n).roots.toFinset = p.roots.toFinset := by
  by_cases hp : p = 0
  · subst hp
    rw [zero_pow hn]
  · apply Finset.ext
    intro a
    rw [Multiset.mem_toFinset, Multiset.mem_toFinset,
      Polynomial.mem_roots (pow_ne_zero n hp), Polynomial.mem_roots hp,
      Polynomial.IsRoot.def, Polynomial.IsRoot.def, Polynomial.eval_pow,
      pow_eq_zero_iff hn]

/-- `(q^n - p^n)` 的根都是 `r` 的根（清分母恒等式 + `p, q` 互素）。 -/
theorem roots_sub_pow_subset {p q r s : K[X]} {n : ℕ}
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0)
    (hcop : IsCoprime p q) (hn : 0 < n)
    (hid : s ^ n * (q ^ n - p ^ n) = r ^ n * q ^ n)
    (hne : q ^ n - p ^ n ≠ 0) :
    (q ^ n - p ^ n).roots.toFinset ⊆ r.roots.toFinset := by
  have hn' : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
  intro a ha
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hne] at ha
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hr]
  have hval : (q ^ n - p ^ n).eval a = 0 := Polynomial.IsRoot.def.mp ha
  have ht : (q.eval a) ^ n - (p.eval a) ^ n = 0 := by
    have := hval
    rwa [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_pow] at this
  have heval : (r.eval a) ^ n * (q.eval a) ^ n = 0 := by
    have this := congrArg (Polynomial.eval a) hid
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub] at this
    rw [ht, mul_zero] at this
    exact this.symm
  rcases mul_eq_zero.mp heval with hr0 | hq0
  · rw [Polynomial.IsRoot.def]
    exact (pow_eq_zero_iff hn').mp hr0
  · exfalso
    have hqa : q.eval a = 0 := (pow_eq_zero_iff hn').mp hq0
    have hpv : p.eval a = 0 := by
      rw [hqa, zero_pow hn', zero_sub, neg_eq_zero] at ht
      exact (pow_eq_zero_iff hn').mp ht
    exact not_isRoot_right_of_isCoprime hcop (Polynomial.IsRoot.def.mpr hpv)
      (Polynomial.IsRoot.def.mpr hqa)

/-- `(p^n)' = 0 ↔ p' = 0`（`p ≠ 0`，`n > 0`，特征零）。 -/
theorem derivative_pow_eq_zero_iff [CharZero K] {p : K[X]} (hp : p ≠ 0)
    {n : ℕ} (hn : 0 < n) : (p ^ n).derivative = 0 ↔ p.derivative = 0 := by
  rw [Polynomial.derivative_pow]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | h2
    · rcases mul_eq_zero.mp h1 with h1' | h1''
      · exact absurd h1'
          (Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)))
      · exact absurd h1'' (pow_ne_zero (n - 1) hp)
    · exact h2
  · intro h
    rw [h, mul_zero]

/-- `wronskianNum p q ≠ 0` 时 `wronskianNum (p^n) (q^n) ≠ 0`。 -/
theorem wronskianNum_pow_ne_zero [CharZero K] {p q : K[X]} {n : ℕ}
    (hp : p ≠ 0) (hq : q ≠ 0) (hcop : IsCoprime p q) (hn : 0 < n)
    (hW : wronskianNum p q ≠ 0) :
    wronskianNum (p ^ n) (q ^ n) ≠ 0 := by
  have hcN : IsCoprime (p ^ n) (q ^ n) := hcop.pow
  intro h0
  have hw : Polynomial.wronskian (p ^ n) (q ^ n) = 0 := by
    rw [wronskianNum_eq_neg_wronskian] at h0
    exact neg_eq_zero.mp h0
  rw [IsCoprime.wronskian_eq_zero_iff hcN] at hw
  have hp' : p.derivative = 0 := (derivative_pow_eq_zero_iff hp hn).mp hw.1
  have hq' : q.derivative = 0 := (derivative_pow_eq_zero_iff hq hn).mp hw.2
  apply hW
  rw [wronskianNum_eq_neg_wronskian]
  have hpq0 : Polynomial.wronskian p q = 0 :=
    (IsCoprime.wronskian_eq_zero_iff hcop).mpr ⟨hp', hq'⟩
  rw [hpq0, neg_zero]

/-- 交换自变量只改变符号。 -/
theorem wronskianNum_comm (p q : K[X]) : wronskianNum q p = - wronskianNum p q := by
  unfold wronskianNum
  ring

/-- 非恒等有理函数解不存在：对数微分下界 `n*d + 1 ≤ |S|` 与
`SizeBudget` 的 `|S| * n ≤ 3 * n * d` 矛盾。 -/
theorem ratFunc_fermat_no_solution_nonconstant [IsAlgClosed K] [CharZero K]
    {p q r s : K[X]} {n : ℕ}
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0)
    (hcop_pq : IsCoprime p q) (hcop_rs : IsCoprime r s)
    (hn : 0 < n) (hn3 : 3 ≤ n) (hW : wronskianNum p q ≠ 0)
    (h : (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) ^ n +
        (algebraMap K[X] (RatFunc K) r / algebraMap K[X] (RatFunc K) s) ^ n = 1) :
    False := by
  have hn' : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
  have hid0 : p ^ n * s ^ n + r ^ n * q ^ n = q ^ n * s ^ n :=
    fermat_polynomial_identity hq hs h
  have hid : s ^ n * (q ^ n - p ^ n) = r ^ n * q ^ n := by
    rw [mul_sub, mul_comm (s ^ n) (q ^ n), mul_comm (s ^ n) (p ^ n), ← hid0]
    ring
  have hne : q ^ n - p ^ n ≠ 0 := by
    intro h0
    have hzero : r ^ n * q ^ n = 0 := by rw [← hid, h0, mul_zero]
    have hr0 : r ^ n = 0 := (mul_eq_zero.mp hzero).resolve_right (pow_ne_zero n hq)
    exact hr ((pow_eq_zero_iff hn').mp hr0)
  have hsubroots : (q ^ n - p ^ n).roots.toFinset ⊆ r.roots.toFinset :=
    roots_sub_pow_subset hp hq hr hs hcop_pq hn hid hne
  have hincl : finiteFiberSet (p ^ n) (q ^ n) ⊆
      p.roots.toFinset ∪ q.roots.toFinset ∪ r.roots.toFinset := by
    intro a ha
    rw [finiteFiberSet, Finset.mem_union, Finset.mem_union] at ha
    rcases ha with (ha1 | ha2) | ha3
    · rw [roots_toFinset_pow p hn'] at ha1
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl ha1)))
    · rw [roots_toFinset_pow q hn'] at ha2
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr ha2)))
    · exact Finset.mem_union.mpr (Or.inr (hsubroots ha3))
  have hW' : wronskianNum q p ≠ 0 := by
    rw [wronskianNum_comm]
    exact neg_ne_zero.mpr hW
  have hN : wronskianNum (p ^ n) (q ^ n) ≠ 0 :=
    wronskianNum_pow_ne_zero hp hq hcop_pq hn hW
  have hN' : wronskianNum (q ^ n) (p ^ n) ≠ 0 :=
    wronskianNum_pow_ne_zero hq hp hcop_pq.symm hn hW'
  have hbase := fiber_card_with_infinity_ge (p := p ^ n) (q := q ^ n)
    (pow_ne_zero n hp) (pow_ne_zero n hq) (hcop_pq.pow) hne hN hN'
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_pow] at hbase
  have hmax : max (n * p.natDegree) (n * q.natDegree) = n * max p.natDegree q.natDegree := by
    apply le_antisymm
    · exact Nat.max_le.mpr
        ⟨Nat.mul_le_mul_left n (le_max_left _ _), Nat.mul_le_mul_left n (le_max_right _ _)⟩
    · rcases le_total p.natDegree q.natDegree with hle | hle
      · have hm : max p.natDegree q.natDegree = q.natDegree :=
          le_antisymm (Nat.max_le.mpr ⟨hle, le_rfl⟩) (le_max_right _ _)
        rw [hm]; exact le_max_right _ _
      · have hm : max p.natDegree q.natDegree = p.natDegree :=
          le_antisymm (Nat.max_le.mpr ⟨le_rfl, hle⟩) (le_max_left _ _)
        rw [hm]; exact le_max_left _ _
  rw [hmax] at hbase
  have hI : (if (p ^ n).natDegree > (q ^ n).natDegree then 1 else 0) ≤
      (if p.natDegree ≠ q.natDegree ∨ r.natDegree < s.natDegree then 1 else 0) := by
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_pow]
    by_cases hgt : q.natDegree < p.natDegree
    · have hlt : n * q.natDegree < n * p.natDegree := Nat.mul_lt_mul_of_pos_left hgt hn
      have hpq' : p.natDegree ≠ q.natDegree := by omega
      rw [if_pos hlt, if_pos (Or.inl hpq')]
    · have hlt : ¬ (n * q.natDegree < n * p.natDegree) := by
        have hle := not_lt.mp hgt
        exact not_lt.mpr (Nat.mul_le_mul_left n hle)
      rw [if_neg hlt]
      exact Nat.zero_le _
  have hfib : fiberCardWithInfinity (p ^ n) (q ^ n) ≤
      (p.roots.toFinset ∪ q.roots.toFinset ∪ r.roots.toFinset).card +
        (if p.natDegree ≠ q.natDegree ∨ r.natDegree < s.natDegree then 1 else 0) := by
    unfold fiberCardWithInfinity
    exact Nat.add_le_add (Finset.card_le_card hincl) hI
  have hlow : n * ratFuncMapDegree p q + 1 ≤
      (p.roots.toFinset ∪ q.roots.toFinset ∪ r.roots.toFinset).card +
        (if p.natDegree ≠ q.natDegree ∨ r.natDegree < s.natDegree then 1 else 0) := by
    rw [ratFuncMapDegree]
    omega
  have hSB := ratFunc_fermat_fiber_card_with_infinity_mul_le hp hq hr hs hcop_pq hcop_rs hn h
  have hmul : (n * ratFuncMapDegree p q + 1) * n ≤ 3 * (n * ratFuncMapDegree p q) :=
    le_trans (Nat.mul_le_mul_right n hlow) hSB
  have h3 : 3 * (n * ratFuncMapDegree p q) = (3 * ratFuncMapDegree p q) * n := by ring
  rw [h3] at hmul
  have hdiv := Nat.le_of_mul_le_mul_right hmul hn
  have hge : 3 * ratFuncMapDegree p q ≤ n * ratFuncMapDegree p q :=
    Nat.mul_le_mul_right _ hn3
  omega

end FormalDerivative
