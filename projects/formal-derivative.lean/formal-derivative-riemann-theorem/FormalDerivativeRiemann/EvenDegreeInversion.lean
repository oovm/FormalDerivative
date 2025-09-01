import FormalDerivativeRiemann.BombieriEvenPrepare
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Separable

set_option maxHeartbeats 2000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 偶数次超椭圆模型的倒数平移归约

设 `D ∈ F[X]` 首一、平方自由、`deg D = 2g+2`（偶数）。取 `D` 的任意一个根 `a`
（只需在某个有限扩域中取得，不必让 `D` 完全分裂），令 `E(T) = D(T + a)`、
`H := E.reverse`，即

  `H(U) = U^{2g+2} · D(a + U⁻¹)`。

本文件（逻辑块 A）证明多项式层面的事实：

* `E` 首一、`deg E = 2g+2`、`E(0) = 0`、`E.coeff 1 = D'(a)`；
* `a` 是单根（`D'(a) ≠ 0`）时 `deg H = 2g+1`（**降为奇数**）；
* `H` 的常数项 = `E` 的首项系数 = `1`，故 `H(0) = 1`；
* 求值恒等式 `H(t⁻¹) · t^d = D(t + a)`（`t ≠ 0`，`d = deg D`）；
* 平方自由 ⇒ 根是单根（有限域完备：`Separable.eval₂_derivative_ne_zero`）。

下一文件（逻辑块 B）证明点数恒等式 `affCount H = affCount D + 1`
（`U = 0` 处两点 `(0, ±1)`，`x = a` 处一点 `(a, 0)`，其余点由
`(x, y) ↦ (x⁻¹, y·x^{-(g+1)})` 对合双射）。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {K : Type*} [Field K] [DecidableEq K]

/-! ## 平移多项式 `E(T) = D(T + a)` -/

/-- 一次项系数 = 导数的常数项。 -/
theorem coeff_one_eq_derivative_coeff_zero (p : K[X]) :
    p.coeff 1 = p.derivative.coeff 0 := by
  rw [Polynomial.coeff_derivative]; simp

/-- 首一多项式平移后仍首一。 -/
theorem monic_comp_X_add_C {D : K[X]} (hD : D.Monic) (a : K) :
    (D.comp (X + C a)).Monic :=
  hD.comp (monic_X_add_C a) (by rw [natDegree_X_add_C]; omega)

/-- 平移后次数不变。 -/
theorem natDegree_comp_X_add_C {D : K[X]} {d : ℕ} (hd : D.natDegree = d)
    (a : K) : (D.comp (X + C a)).natDegree = d := by
  rw [Polynomial.natDegree_comp, natDegree_X_add_C, hd, Nat.mul_one]

/-- 平移多项式的一次项系数 = 原多项式导数在平移点的值。 -/
theorem coeff_one_comp_X_add_C (D : K[X]) (a : K) :
    (D.comp (X + C a)).coeff 1 = D.derivative.eval a := by
  rw [coeff_one_eq_derivative_coeff_zero, Polynomial.derivative_comp,
    Polynomial.derivative_X_add_C, one_mul, Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add]

/-! ## 倒数平移 `H = (D(X + a)).reverse` -/

/-- **倒数平移多项式**：`invTrans D a = reverse (D(X + a))`，
几何含义 `H(U) = U^d · D(a + U⁻¹)`（`d = deg D`）。 -/
noncomputable def invTrans (D : K[X]) (a : K) : K[X] :=
  (D.comp (X + C a)).reverse

/-- **求值恒等式**：`t ≠ 0` 时 `H.eval t⁻¹ · t^d = D.eval (t + a)`。
由 `eval₂_reflect_mul_pow`（`reflect E.natDegree E = E.reverse`）。 -/
theorem eval_invTrans_mul_pow {D : K[X]} {d : ℕ} (hd : D.natDegree = d)
    {a t : K} (ht : t ≠ 0) : (invTrans D a).eval t⁻¹ * t ^ d = D.eval (t + a) := by
  set E : K[X] := D.comp (X + C a) with hE
  have hEd : E.natDegree = d := natDegree_comp_X_add_C hd a
  haveI : Invertible t := ⟨t⁻¹, by field_simp, by field_simp⟩
  have h := Polynomial.eval₂_reflect_mul_pow (RingHom.id K) t d E (by rw [hEd])
  have hrev : Polynomial.reflect d E = invTrans D a := by
    rw [← hEd]
    show Polynomial.reflect E.natDegree E = (D.comp (X + C a)).reverse
    rfl
  have hinv : (⅟ t) = (t⁻¹ : K) :=
    eq_inv_of_mul_eq_one_left (Invertible.invOf_mul_self (a := t))
  rw [hrev, hinv] at h
  have hgoal : (invTrans D a).eval t⁻¹ * t ^ d = E.eval t := h
  rw [hgoal]
  show (D.comp (X + C a)).eval t = D.eval (t + a)
  rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]

/-- **求值恒等式（正向）**：`t ≠ 0` 时 `H.eval t = t^d · D.eval (a + t⁻¹)`。 -/
theorem eval_invTrans {D : K[X]} {d : ℕ} (hd : D.natDegree = d)
    {a t : K} (ht : t ≠ 0) :
    (invTrans D a).eval t = t ^ d * D.eval (a + t⁻¹) := by
  have h := eval_invTrans_mul_pow hd (a := a) (t := t⁻¹) (inv_ne_zero ht)
  rw [inv_inv, inv_pow] at h
  rw [add_comm]
  field_simp at h ⊢
  exact h

/-- **降次**：`a` 是单根（`D(a) = 0`、`D'(a) ≠ 0`）时 `deg H = d - 1`。 -/
theorem natDegree_invTrans {D : K[X]} {d : ℕ} (hd : D.natDegree = d)
    (hd1 : 1 ≤ d) {a : K} (hroot : D.eval a = 0) (hsimple : D.derivative.eval a ≠ 0) :
    (invTrans D a).natDegree = d - 1 := by
  classical
  set E : K[X] := D.comp (X + C a) with hE
  have hEd : E.natDegree = d := natDegree_comp_X_add_C hd a
  have hE0 : E.eval 0 = 0 := by
    rw [hE, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      zero_add]
    exact hroot
  have hE1 : E.coeff 1 ≠ 0 := by rw [coeff_one_comp_X_add_C]; exact hsimple
  have hc1 : (invTrans D a).coeff (d - 1) = E.coeff 1 := by
    rw [invTrans, Polynomial.coeff_reverse, hEd, revAt_le (by omega : d - 1 ≤ d)]
    rw [show d - (d - 1) = 1 from by omega]
  have hcd : (invTrans D a).coeff d = 0 := by
    rw [invTrans, Polynomial.coeff_reverse, hEd, revAt_le (Nat.le_refl d), Nat.sub_self,
      Polynomial.coeff_zero_eq_eval_zero]
    exact hE0
  have hEc : ∀ n, (invTrans D a).coeff n = E.coeff (revAt d n) := by
    intro n
    rw [invTrans, Polynomial.coeff_reverse, ← hE, hEd]
  refine Nat.le_antisymm ?_ (le_natDegree_of_ne_zero (hc1 ▸ hE1))
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro m hm
  have hmsucc : (d - 1).succ ≤ m := Nat.succ_le_of_lt hm
  rcases Nat.eq_or_lt_of_le hmsucc with h | h
  · subst h
    rw [hEc, show ((d - 1).succ : ℕ) = d from Nat.sub_add_cancel hd1,
      revAt_le (Nat.le_refl d), Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero]
    exact hE0
  · rw [hEc, revAt_eq_self_of_lt (by omega : d < m)]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hEd]; omega)

/-- **常数项**：`H.coeff 0 = E.leadingCoeff = 1`（不需要根条件）。 -/
theorem coeff_zero_invTrans {D : K[X]} (hD : D.Monic) (a : K) :
    (invTrans D a).coeff 0 = 1 := by
  rw [invTrans, Polynomial.coeff_zero_reverse]
  exact (monic_comp_X_add_C hD a).leadingCoeff

/-- **`H(0) = 1`**：故 `U = 0` 处曲线 `V² = H(U)` 恰有两个点 `(0, ±1)`。 -/
theorem eval_zero_invTrans {D : K[X]} (hD : D.Monic) (a : K) :
    (invTrans D a).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_zero_invTrans hD]

/-! ## 平方自由 ⇒ 单根（有限域完备） -/

/-- **平方自由模的根是单根**：`D` 平方自由（`K` 有限），`a` 在任意扩域中
满足 `D(a) = 0`，则 `D'(a) ≠ 0`。证明：完备域上平方自由 ⇒ 可分，
可分多项式在根处导数非零。 -/
theorem derivative_ne_zero_of_root_of_squarefree {L : Type*} [Field L] [Algebra K L]
    [Fintype K] {D : K[X]} (hsf : Squarefree D) {a : L}
    (ha : D.eval₂ (algebraMap K L) a = 0) :
    (D.derivative).eval₂ (algebraMap K L) a ≠ 0 := by
  have hsep : D.Separable := PerfectField.separable_iff_squarefree.mpr hsf
  exact hsep.eval₂_derivative_ne_zero (algebraMap K L) ha


/-! ## 点数恒等式（逻辑块 B） -/

/-- **仿射点数恒等式**：`K` 特征不为二，`D` 首一、`deg D = 2g+2`、`a` 为单根时

  `affCount (invTrans D a) = affCount D + 1`。

证明：`U = 0` 处 `V² = H(0) = 1` 恰两点 `(0, ±1)`；`x = a` 处（平移到 `E` 后 `x = 0`）
`y² = E(0) = 0` 恰一点 `(0, 0)`；其余点由对合
`(x, y) ↦ (x⁻¹, y·(x⁻¹)^{g+1})` 双射。 -/
theorem affCount_invTrans [Fintype K] (h2 : (2 : K) ≠ 0) {D : K[X]} {g : ℕ}
    (hD : D.Monic) (hd : D.natDegree = 2 * g + 2) {a : K}
    (hroot : D.eval a = 0) (hsimple : D.derivative.eval a ≠ 0) :
    affCount (invTrans D a) = affCount D + 1 := by
  classical
  set E : K[X] := D.comp (X + C a) with hE
  have hEd : E.natDegree = 2 * g + 2 := natDegree_comp_X_add_C hd a
  have hE0 : E.eval 0 = 0 := by
    rw [hE, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      zero_add]
    exact hroot
  have hH0 : (invTrans D a).eval 0 = 1 := eval_zero_invTrans hD a
  -- 求值恒等式：`w ≠ 0` 时 `H.eval w⁻¹ = E.eval w · (w⁻¹)^(2g+2)`
  have key : ∀ {w : K}, w ≠ 0 →
      (invTrans D a).eval w⁻¹ = E.eval w * (w⁻¹) ^ (2 * g + 2) := by
    intro w hw
    have heval : E.eval w = D.eval (w + a) := by
      rw [hE, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C]
    have h1 : (invTrans D a).eval w⁻¹ * w ^ (2 * g + 2) = E.eval w := by
      rw [heval, eval_invTrans_mul_pow hd (a := a) (t := w) hw]
    have hpw : (w : K) ^ (2 * g + 2) ≠ 0 := pow_ne_zero _ hw
    have hinv : (w⁻¹ : K) ^ (2 * g + 2) = (w ^ (2 * g + 2))⁻¹ := by rw [inv_pow]
    rw [← h1, hinv, mul_assoc, mul_inv_cancel₀ hpw, mul_one]
  -- 两侧点集
  set S : Finset (K × K) :=
      (Finset.univ : Finset (K × K)).filter (fun p : K × K =>
        p.2 ^ 2 = (invTrans D a).eval p.1) with hSdef
  set T : Finset (K × K) :=
      (Finset.univ : Finset (K × K)).filter (fun p : K × K =>
        p.2 ^ 2 = E.eval p.1) with hTdef
  set S0 := S.filter (fun p : K × K => p.1 = 0) with hS0
  set S1 := S.filter (fun p : K × K => p.1 ≠ 0) with hS1
  set T0 := T.filter (fun p : K × K => p.1 = 0) with hT0
  set T1 := T.filter (fun p : K × K => p.1 ≠ 0) with hT1
  -- 不交分解
  have hSunion : S = S0 ∪ S1 := by
    rw [hS0, hS1]
    refine Finset.ext fun p => ?_
    simp only [hSdef, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hp : p.1 = 0 <;> simp [hp]
  have hTunion : T = T0 ∪ T1 := by
    rw [hT0, hT1]
    refine Finset.ext fun p => ?_
    simp only [hTdef, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hp : p.1 = 0 <;> simp [hp]
  have hSdisj : Disjoint S0 S1 := by
    rw [hS0, hS1]
    refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
    simp only [Finset.mem_filter, hSdef, Finset.mem_univ, true_and] at hp1 hp2
    exact absurd hp1.2 hp2.2
  have hTdisj : Disjoint T0 T1 := by
    rw [hT0, hT1]
    refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
    simp only [Finset.mem_filter, hTdef, Finset.mem_univ, true_and] at hp1 hp2
    exact absurd hp1.2 hp2.2
  have hScard : S.card = S0.card + S1.card := by
    rw [hSunion, Finset.card_union_of_disjoint hSdisj]
  have hTcard : T.card = T0.card + T1.card := by
    rw [hTunion, Finset.card_union_of_disjoint hTdisj]
  -- `S0 = {(0, 1), (0, -1)}`：`V² = H(0) = 1`，特征非二
  have hS0eq : S0 = {(0, 1), (0, -1)} := by
    refine Finset.ext fun p => ?_
    rcases p with ⟨x, y⟩
    simp only [hS0, hSdef, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hV, rfl⟩
      rw [hH0] at hV
      have hfac : (y - 1) * (y + 1) = 0 := by
        rw [show (y - 1) * (y + 1) = y ^ 2 - 1 by ring, hV, sub_self]
      rcases mul_eq_zero.mp hfac with h | h
      · left; exact ⟨rfl, sub_eq_zero.mp h⟩
      · right; exact ⟨rfl, eq_neg_iff_add_eq_zero.mpr h⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨by rw [pow_two, mul_one, hH0], rfl⟩
      · exact ⟨by rw [hH0]; norm_num, rfl⟩
  -- `T0 = {(0, 0)}`：`y² = E(0) = 0`
  have hT0eq : T0 = {(0, 0)} := by
    refine Finset.ext fun p => ?_
    rcases p with ⟨x, y⟩
    simp only [hT0, hTdef, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro ⟨hV, rfl⟩
      rw [hE0] at hV
      exact ⟨rfl, sq_eq_zero_iff.mp hV⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨by rw [pow_two, mul_zero, hE0], rfl⟩
  -- `S0` 的基数为 2（特征非二）
  have hS0card : S0.card = 2 := by
    rw [hS0eq]
    have hone : (1 : K) ≠ -1 := by
      intro hc
      have hzero : (2 : K) = 0 := by
        have h2eq : (2 : K) = 1 + (-1) := by rw [← hc]; norm_num
        rw [h2eq]; norm_num
      exact h2 hzero
    exact Finset.card_pair (by simpa [Prod.mk.injEq] using hone)
  -- `T0` 的基数为 1
  have hT0card : T0.card = 1 := by rw [hT0eq, Finset.card_singleton]
  -- `S1 ↔ T1` 双射：`(U, V) ↦ (U⁻¹, V·(U⁻¹)^{g+1})`
  have hbij : S1.card = T1.card := by
    refine Finset.card_bij (fun pt _ => (pt.1⁻¹, pt.2 * (pt.1⁻¹) ^ (g + 1))) ?_ ?_ ?_
    · intro pt hpt
      simp only [hS1, hSdef, Finset.mem_filter, Finset.mem_univ, true_and] at hpt
      simp only [hT1, hTdef, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, inv_ne_zero hpt.2⟩
      have hU : pt.1 ≠ 0 := hpt.2
      have hV : pt.2 ^ 2 = (invTrans D a).eval pt.1 := hpt.1
      calc (pt.2 * (pt.1⁻¹) ^ (g + 1)) ^ 2
          = pt.2 ^ 2 * ((pt.1⁻¹) ^ (g + 1)) ^ 2 := by ring
        _ = (invTrans D a).eval pt.1 * (pt.1⁻¹) ^ (2 * g + 2) := by
            rw [hV, ← pow_mul]; congr 1; ring
        _ = E.eval pt.1⁻¹ := by
            have hk : (invTrans D a).eval pt.1 = E.eval pt.1⁻¹ * pt.1 ^ (2 * g + 2) := by
              have := key (inv_ne_zero hU)
              rwa [inv_inv] at this
            rw [hk, mul_assoc, ← mul_pow, mul_inv_cancel₀ hU, one_pow, mul_one]
    · intro p hp1 q hp2 hpq
      rcases p with ⟨x, y⟩
      rcases q with ⟨x', y'⟩
      simp only [Prod.mk.injEq] at hpq
      have hxx : x = x' := inv_inj.mp hpq.1
      subst hxx
      refine Prod.ext rfl (mul_right_cancel₀ (pow_ne_zero _ (inv_ne_zero ?_)) hpq.2)
      simp only [hS1, hSdef, Finset.mem_filter, Finset.mem_univ, true_and] at hp1
      exact hp1.2
    · intro q hq
      refine ⟨(q.1⁻¹, q.2 * (q.1⁻¹) ^ (g + 1)), ?_, ?_⟩
      · simp only [hS1, hSdef, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, inv_ne_zero ?_⟩
        · have hq' : q.1 ≠ 0 := by
            simp only [hT1, hTdef, Finset.mem_filter, Finset.mem_univ, true_and] at hq
            exact hq.2
          have hkey := key hq'
          have hV : q.2 ^ 2 = E.eval q.1 := by
            simp only [hT1, hTdef, Finset.mem_filter, Finset.mem_univ, true_and] at hq
            exact hq.1
          calc (q.2 * (q.1⁻¹) ^ (g + 1)) ^ 2
              = q.2 ^ 2 * (q.1⁻¹) ^ (2 * g + 2) := by ring
            _ = E.eval q.1 * (q.1⁻¹) ^ (2 * g + 2) := by rw [hV]
            _ = (invTrans D a).eval q.1⁻¹ := hkey.symm
        · have hq' : q.1 ≠ 0 := by
            simp only [hT1, hTdef, Finset.mem_filter, Finset.mem_univ, true_and] at hq
            exact hq.2
          exact hq'
      · have hq' : q.1 ≠ 0 := by
          simp only [hT1, hTdef, Finset.mem_filter, Finset.mem_univ, true_and] at hq
          exact hq.2
        refine Prod.ext (inv_inv _) ?_
        have hpow : (q.1⁻¹ : K) ^ (g + 1) * q.1 ^ (g + 1) = 1 := by
          rw [← mul_pow, inv_mul_cancel₀ hq', one_pow]
        calc q.2 * (q.1⁻¹) ^ (g + 1) * ((q.1⁻¹)⁻¹) ^ (g + 1)
            = q.2 * (q.1⁻¹) ^ (g + 1) * q.1 ^ (g + 1) := by rw [inv_inv]
          _ = q.2 * ((q.1⁻¹) ^ (g + 1) * q.1 ^ (g + 1)) := by ring
          _ = q.2 * 1 := by rw [hpow]
          _ = q.2 := mul_one _
  -- 组装
  calc affCount (invTrans D a)
      = S.card := rfl
    _ = S0.card + S1.card := hScard
    _ = 2 + T1.card := by rw [hS0card, hbij]
    _ = 1 + T.card := by
        rw [hTcard, hT0card]
        omega
    _ = affCount E + 1 := by
        unfold affCount
        rw [← hTdef, Nat.add_comm]
    _ = affCount D + 1 := by rw [affCount_comp_X_add_C]

end FormalDerivativeRiemann
