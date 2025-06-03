import FormalDerivativeRiemann.OddCharPointCount
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.Polynomial.DegreeLT

set_option maxHeartbeats 2000000
set_option autoImplicit false

/-!
# Bombieri–Stepanov 构造：`y²=f(x)` 上的仿射函数模型

本文件为 Bombieri 的 Frobenius 幂论证建立显式多项式模型。仿射函数记作
`u = A(x) + y·B(x)`，其到 `F(x)` 的范数为

`normPoly u = A² - f·B²`，

无穷远极点阶 `poleOrder u` 等于范数的次数。核心事实：

* `poleOrder` 的加法上界与乘法上界；
* `p^μ` 次幂 `powFrob`：`(A+yB)^{p^μ} = A^{p^μ} + y·f^{(p^μ-1)/2}·B^{p^μ}`；
* 范数零点计数：若 `u` 在若干 `F_q`-点消失，则消失点数不超过 `normPoly u` 的次数。

这些是把"辅助函数在整条曲线的有理点上消失"转成次数预算的全部代数输入。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {F : Type*} [Field F]

/-- 曲线 `y²=f(x)` 上的仿射函数 `A(x)+y·B(x)`。 -/
structure CFunc (f : F[X]) where
  A : F[X]
  B : F[X]

namespace CFunc

variable {f : F[X]}

/-- 求值 `(A+yB)(x,y) = A(x)+y·B(x)`。 -/
noncomputable def eval (u : CFunc f) (x y : F) : F := u.A.eval x + y * u.B.eval x

/-- 范数 `A² - f·B²`。 -/
noncomputable def normPoly (u : CFunc f) : F[X] := u.A ^ 2 - f * u.B ^ 2

/-- 无穷远极点阶（由范数次数读出）。 -/
noncomputable def poleOrder (u : CFunc f) : ℕ := (normPoly u).natDegree

/-- 加法。 -/
noncomputable def add (u v : CFunc f) : CFunc f := ⟨u.A + v.A, u.B + v.B⟩

/-- 乘法。 -/
noncomputable def mul (u v : CFunc f) : CFunc f :=
  ⟨u.A * v.A + f * u.B * v.B, u.A * v.B + u.B * v.A⟩

/-- 数乘。 -/
noncomputable def smul (c : F) (u : CFunc f) : CFunc f := ⟨C c * u.A, C c * u.B⟩

/-! ## 次数基本事实 -/

/-- `A²` 的次数恰为 `2·deg A`。 -/
theorem natDegree_sq (A : F[X]) : (A ^ 2).natDegree = 2 * A.natDegree := by
  by_cases hA : A = 0
  · simp [hA]
  · rw [Polynomial.natDegree_pow'
      (pow_ne_zero 2 (Polynomial.leadingCoeff_ne_zero.mpr hA))]

/-- `f·B²` 的次数恰为 `3 + 2·deg B`（`deg f = 3`，`B ≠ 0`）。 -/
theorem natDegree_f_mul_sq (hdeg : f.natDegree = 3) {B : F[X]} (hB : B ≠ 0) :
    (f * B ^ 2).natDegree = 3 + 2 * B.natDegree := by
  have hf : f ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at hdeg
    omega
  have hB2 : B ^ 2 ≠ 0 := pow_ne_zero 2 hB
  rw [Polynomial.natDegree_mul hf hB2, natDegree_sq, hdeg]

/-- 范数为零当且仅当函数为零（`deg f = 3`）。 -/
theorem normPoly_eq_zero_iff (hdeg : f.natDegree = 3) (u : CFunc f) :
    normPoly u = 0 ↔ u.A = 0 ∧ u.B = 0 := by
  constructor
  · intro h
    have hsq : u.A ^ 2 = f * u.B ^ 2 := sub_eq_zero.mp h
    by_cases hB : u.B = 0
    · have hsq' : u.A ^ 2 = 0 := by simpa [hB] using hsq
      exact ⟨(pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)).mp hsq', hB⟩
    · have hf : f ≠ 0 := by
        intro hf0
        rw [hf0, Polynomial.natDegree_zero] at hdeg
        omega
      have hA : u.A ≠ 0 := by
        intro hA
        rw [hA, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at hsq
        have hB2 : u.B ^ 2 ≠ 0 := pow_ne_zero 2 hB
        exact (mul_ne_zero hf hB2) hsq.symm
      have h1 : (u.A ^ 2).natDegree = 2 * u.A.natDegree := natDegree_sq u.A
      have h2 : (f * u.B ^ 2).natDegree = 3 + 2 * u.B.natDegree :=
        natDegree_f_mul_sq hdeg hB
      have : 2 * u.A.natDegree = 3 + 2 * u.B.natDegree := by
        rw [← h1, hsq, h2]
      omega
  · rintro ⟨hA, hB⟩
    simp [normPoly, hA, hB]

/-- 范数次数上界：`≤ max (2·deg A) (2·deg B + 3)`。 -/
theorem natDegree_normPoly_le (hdeg : f.natDegree = 3) (u : CFunc f) :
    (normPoly u).natDegree ≤ max (2 * u.A.natDegree) (2 * u.B.natDegree + 3) := by
  have h1 : (u.A ^ 2).natDegree ≤ 2 * u.A.natDegree := natDegree_pow_le
  have h2 : (f * u.B ^ 2).natDegree ≤ 3 + 2 * u.B.natDegree := by
    calc (f * u.B ^ 2).natDegree ≤ f.natDegree + (u.B ^ 2).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 3 + (2 * u.B.natDegree) := by
          have := natDegree_pow_le (p := u.B) (n := 2)
          omega
  have hmain : (normPoly u).natDegree
      ≤ max (u.A ^ 2).natDegree (f * u.B ^ 2).natDegree :=
    Polynomial.natDegree_sub_le _ _
  exact hmain.trans (max_le_max h1 (by omega))

/-- 若分量次数满足界，则极点阶不超过 `n`。 -/
theorem poleOrder_le_of_deg_le (hdeg : f.natDegree = 3) {n : ℕ} {u : CFunc f}
    (hA : 2 * u.A.natDegree ≤ n) (hB : 2 * u.B.natDegree + 3 ≤ n) :
    poleOrder u ≤ n :=
  (natDegree_normPoly_le hdeg u).trans (max_le hA hB)

/-- `2·deg A ≤ poleOrder`。 -/
theorem two_mul_natDegree_le_poleOrder (hdeg : f.natDegree = 3) (u : CFunc f) :
    2 * u.A.natDegree ≤ poleOrder u := by
  by_cases hA : u.A = 0
  · simp [hA]
  · by_cases hB : u.B = 0
    · have hnorm : normPoly u = u.A ^ 2 := by simp [normPoly, hB]
      rw [poleOrder, hnorm, natDegree_sq]
    · have h1 : (u.A ^ 2).natDegree = 2 * u.A.natDegree := natDegree_sq u.A
      have h2 : (f * u.B ^ 2).natDegree = 3 + 2 * u.B.natDegree :=
          natDegree_f_mul_sq hdeg hB
      have hne : (u.A ^ 2).natDegree ≠ (f * u.B ^ 2).natDegree := by
        rw [h1, h2]
        omega
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · rw [poleOrder, normPoly,
          Polynomial.natDegree_sub_eq_right_of_natDegree_lt hlt, h2]
        omega
      · rw [poleOrder, normPoly,
          Polynomial.natDegree_sub_eq_left_of_natDegree_lt hgt, h1]

/-- `B ≠ 0` 时 `2·deg B + 3 ≤ poleOrder`。 -/
theorem natDegree_B_add_three_le_poleOrder (hdeg : f.natDegree = 3) {u : CFunc f}
    (hB : u.B ≠ 0) : 2 * u.B.natDegree + 3 ≤ poleOrder u := by
  have h2 : (f * u.B ^ 2).natDegree = 3 + 2 * u.B.natDegree :=
    natDegree_f_mul_sq hdeg hB
  by_cases hA : u.A = 0
  · have hnorm : normPoly u = -(f * u.B ^ 2) := by
      simp [normPoly, hA]
    rw [poleOrder, hnorm, Polynomial.natDegree_neg, h2]
    omega
  · have h1 : (u.A ^ 2).natDegree = 2 * u.A.natDegree := natDegree_sq u.A
    have hne : (u.A ^ 2).natDegree ≠ (f * u.B ^ 2).natDegree := by
      rw [h1, h2]
      omega
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · rw [poleOrder, normPoly,
        Polynomial.natDegree_sub_eq_right_of_natDegree_lt hlt, h2]
      omega
    · rw [poleOrder, normPoly,
        Polynomial.natDegree_sub_eq_left_of_natDegree_lt hgt, h1]
      omega

/-! ## 加法与乘法 -/

/-- 范数的加法展开。 -/
theorem normPoly_add (u v : CFunc f) :
    normPoly (add u v) = normPoly u + normPoly v
      + (2 * (u.A * v.A) - 2 * (f * u.B * v.B)) := by
  unfold normPoly add
  ring

/-- **极点阶的加法上界**：`poleOrder(u+v) ≤ max (poleOrder u) (poleOrder v)`。 -/
theorem poleOrder_add_le (hdeg : f.natDegree = 3) (u v : CFunc f) :
    poleOrder (add u v) ≤ max (poleOrder u) (poleOrder v) := by
  set M := max (poleOrder u) (poleOrder v) with hM
  have h1 : (normPoly u).natDegree ≤ M := le_max_left _ _
  have h2 : (normPoly v).natDegree ≤ M := le_max_right _ _
  have htwo : (2 : F[X]) = C 2 := (Polynomial.C_ofNat 2).symm
  -- 交叉项 `2·A_u·A_v`
  have h3 : (2 * (u.A * v.A)).natDegree ≤ M := by
    rw [htwo]
    refine (Polynomial.natDegree_C_mul_le (2 : F) (u.A * v.A)).trans ?_
    have hAu := two_mul_natDegree_le_poleOrder hdeg u
    have hAv := two_mul_natDegree_le_poleOrder hdeg v
    have hmul := Polynomial.natDegree_mul_le (p := u.A) (q := v.A)
    omega
  -- 交叉项 `2·f·B_u·B_v`
  have h4 : (2 * (f * u.B * v.B)).natDegree ≤ M := by
    by_cases huB : u.B = 0
    · simp [huB]
    · by_cases hvB : v.B = 0
      · simp [hvB]
      · rw [htwo]
        refine (Polynomial.natDegree_C_mul_le (2 : F) (f * u.B * v.B)).trans ?_
        have hbu := natDegree_B_add_three_le_poleOrder hdeg huB
        have hbv := natDegree_B_add_three_le_poleOrder hdeg hvB
        have hmul : (f * u.B * v.B).natDegree
            ≤ f.natDegree + u.B.natDegree + v.B.natDegree := by
          calc (f * u.B * v.B).natDegree
              ≤ (f * u.B).natDegree + v.B.natDegree := Polynomial.natDegree_mul_le
            _ ≤ (f.natDegree + u.B.natDegree) + v.B.natDegree := by
                have := Polynomial.natDegree_mul_le (p := f) (q := u.B)
                omega
        omega
  have hXY : (2 * (u.A * v.A) - 2 * (f * u.B * v.B)).natDegree ≤ M :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le h3 h4)
  have h5 : (normPoly u + normPoly v).natDegree ≤ M :=
    (Polynomial.natDegree_add_le (p := normPoly u) (q := normPoly v)).trans
      (max_le h1 h2)
  have h6 : (normPoly u + normPoly v
        + (2 * (u.A * v.A) - 2 * (f * u.B * v.B))).natDegree ≤ M :=
    (Polynomial.natDegree_add_le (p := normPoly u + normPoly v)
      (q := 2 * (u.A * v.A) - 2 * (f * u.B * v.B))).trans (max_le h5 hXY)
  rw [poleOrder, normPoly_add]
  exact h6

/-- 范数的乘法性。 -/
theorem normPoly_mul (u v : CFunc f) :
    normPoly (mul u v) = normPoly u * normPoly v := by
  unfold normPoly mul
  ring

/-- **极点阶的乘法上界**：`poleOrder(u·v) ≤ poleOrder u + poleOrder v`。 -/
theorem poleOrder_mul_le (u v : CFunc f) :
    poleOrder (mul u v) ≤ poleOrder u + poleOrder v := by
  rw [poleOrder, normPoly_mul]
  exact Polynomial.natDegree_mul_le

/-- 零函数。 -/
noncomputable def zero : CFunc f := ⟨0, 0⟩

/-- 加法求值。 -/
theorem eval_add (u v : CFunc f) (x y : F) :
    eval (add u v) x y = eval u x y + eval v x y := by
  unfold eval add
  simp only [Polynomial.eval_add]
  ring

/-- 乘法求值（在 `y²=f(x)` 上）。 -/
theorem eval_mul {x y : F} (hy : y ^ 2 = f.eval x) (u v : CFunc f) :
    eval (mul u v) x y = eval u x y * eval v x y := by
  unfold eval mul
  simp only [Polynomial.eval_add, Polynomial.eval_mul]
  have hy' : y * y = f.eval x := by rw [← pow_two]; exact hy
  linear_combination (-(u.B.eval x * v.B.eval x)) * hy'

/-! ## 非零函数的极点阶严格性 -/

/-- 非零范数函数的极点阶乘法性：`poleOrder(u·v) = poleOrder u + poleOrder v`。 -/
theorem poleOrder_mul_eq {u v : CFunc f}
    (hnu : normPoly u ≠ 0) (hnv : normPoly v ≠ 0) :
    poleOrder (mul u v) = poleOrder u + poleOrder v := by
  unfold poleOrder
  rw [normPoly_mul, Polynomial.natDegree_mul hnu hnv]

/-- **严格支配**：若 `poleOrder v < poleOrder u`，则 `poleOrder(u+v) = poleOrder u`。 -/
theorem poleOrder_add_of_gt (hdeg : f.natDegree = 3) {u v : CFunc f}
    (hnu : normPoly u ≠ 0) (h : poleOrder v < poleOrder u) :
    poleOrder (add u v) = poleOrder u := by
  have htwo : (2 : F[X]) = C 2 := (Polynomial.C_ofNat 2).symm
  have hAu := two_mul_natDegree_le_poleOrder hdeg u
  have hAv := two_mul_natDegree_le_poleOrder hdeg v
  -- 余项 `R = normPoly v + (2A_uA_v - 2fB_uB_v)` 次数严格小于 `poleOrder u`
  have hR1 : (normPoly v).natDegree < poleOrder u := h
  have h3 : (2 * (u.A * v.A)).natDegree < poleOrder u := by
    rw [htwo]
    have hle : (C 2 * (u.A * v.A)).natDegree ≤ (u.A * v.A).natDegree :=
      Polynomial.natDegree_C_mul_le (2 : F) (u.A * v.A)
    have hlt : (u.A * v.A).natDegree < poleOrder u := by
      have hmul := Polynomial.natDegree_mul_le (p := u.A) (q := v.A)
      omega
    omega
  have h4 : (2 * (f * u.B * v.B)).natDegree < poleOrder u := by
    by_cases huB : u.B = 0
    · simp [huB]
      omega
    · by_cases hvB : v.B = 0
      · simp [hvB]
        omega
      · rw [htwo]
        have hle : (C 2 * (f * u.B * v.B)).natDegree
            ≤ (f * u.B * v.B).natDegree :=
          Polynomial.natDegree_C_mul_le (2 : F) (f * u.B * v.B)
        have hbu := natDegree_B_add_three_le_poleOrder hdeg huB
        have hbv := natDegree_B_add_three_le_poleOrder hdeg hvB
        have hmul : (f * u.B * v.B).natDegree
            ≤ f.natDegree + u.B.natDegree + v.B.natDegree := by
          calc (f * u.B * v.B).natDegree
              ≤ (f * u.B).natDegree + v.B.natDegree := Polynomial.natDegree_mul_le
            _ ≤ (f.natDegree + u.B.natDegree) + v.B.natDegree := by
                have := Polynomial.natDegree_mul_le (p := f) (q := u.B)
                omega
        omega
  have hXY : (2 * (u.A * v.A) - 2 * (f * u.B * v.B)).natDegree < poleOrder u :=
    (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt h3 h4)
  have hR2 : (normPoly v + (2 * (u.A * v.A) - 2 * (f * u.B * v.B))).natDegree
      < poleOrder u :=
    (Polynomial.natDegree_add_le (p := normPoly v)
      (q := 2 * (u.A * v.A) - 2 * (f * u.B * v.B))).trans_lt (max_lt hR1 hXY)
  have hnorm : normPoly (add u v) = normPoly u
      + (normPoly v + (2 * (u.A * v.A) - 2 * (f * u.B * v.B))) := by
    rw [normPoly_add]
    ring
  unfold poleOrder
  rw [hnorm, Polynomial.natDegree_add_eq_left_of_natDegree_lt hR2]

/-! ## Frobenius 幂 -/

section Frobenius

variable (p : ℕ) [Fact p.Prime] [CharP F p]

/-- `p^μ` 次幂（Frobenius 幂）：`(A+yB)^{p^μ} = A^{p^μ} + y·f^{p^μ/2}·B^{p^μ}`。 -/
noncomputable def powFrob (μ : ℕ) (u : CFunc f) : CFunc f :=
  ⟨u.A ^ (p ^ μ), f ^ (p ^ μ / 2) * u.B ^ (p ^ μ)⟩

/-- `p` 为奇素数。 -/
theorem p_odd (hp2 : p ≠ 2) : Odd p :=
  Nat.Prime.odd_of_ne_two (Fact.out) hp2

/-- 范数与 Frobenius 幂交换：`N(u^{p^μ}) = N(u)^{p^μ}`。 -/
theorem normPoly_powFrob (hp2 : p ≠ 2) (μ : ℕ) (u : CFunc f) :
    normPoly (powFrob p μ u) = (normPoly u) ^ (p ^ μ) := by
  set e := p ^ μ with hedef
  set k := e / 2 with hkdef
  have hoddmod : (p ^ μ) % 2 = 1 := Nat.odd_iff.mp (Odd.pow (p_odd p hp2))
  have h2k : 2 * k = e - 1 := Nat.two_mul_odd_div_two hoddmod
  have hA : (u.A ^ e) ^ 2 = u.A ^ (2 * e) := by
    rw [← pow_mul]
    congr 1
    omega
  have hB : (u.B ^ e) ^ 2 = u.B ^ (2 * e) := by
    rw [← pow_mul]
    congr 1
    omega
  have hf : f * (f ^ k) ^ 2 = f ^ e := by
    rw [← pow_mul, ← pow_succ']
    congr 1
    omega
  have hlhs : normPoly (powFrob p μ u) = u.A ^ (2 * e) - f ^ e * u.B ^ (2 * e) := by
    unfold normPoly powFrob
    dsimp only
    rw [mul_pow, ← mul_assoc, hA, hB, hf]
  have hrhs : (normPoly u) ^ e = u.A ^ (2 * e) - f ^ e * u.B ^ (2 * e) := by
    unfold normPoly
    rw [sub_pow_char_pow, mul_pow]
    rw [show (u.A ^ 2) ^ e = u.A ^ (2 * e) by rw [← pow_mul]]
    rw [show (u.B ^ 2) ^ e = u.B ^ (2 * e) by rw [← pow_mul]]
  rw [hlhs, hrhs]

/-- Frobenius 幂的极点阶上界：`≤ p^μ · poleOrder u`。 -/
theorem poleOrder_powFrob_le (hp2 : p ≠ 2) (μ : ℕ) (u : CFunc f) :
    poleOrder (powFrob p μ u) ≤ p ^ μ * poleOrder u := by
  rw [poleOrder, normPoly_powFrob p hp2]
  simpa [poleOrder] using
    (natDegree_pow_le (p := normPoly u) (n := p ^ μ))

/-- 求值与 Frobenius 幂交换（在 `y²=f(x)` 上）。 -/
theorem eval_powFrob (hp2 : p ≠ 2) (μ : ℕ) (u : CFunc f) {x y : F}
    (hy : y ^ 2 = f.eval x) :
    eval (powFrob p μ u) x y = (eval u x y) ^ (p ^ μ) := by
  set e := p ^ μ with hedef
  set k := e / 2 with hkdef
  have hoddmod : (p ^ μ) % 2 = 1 := Nat.odd_iff.mp (Odd.pow (p_odd p hp2))
  have hek : e = 2 * k + 1 := by
    have h2k : 2 * k = e - 1 := Nat.two_mul_odd_div_two hoddmod
    have hepos : 0 < e := pow_pos (Nat.Prime.pos (Fact.out)) μ
    omega
  have hye : y ^ e = y * (y ^ 2) ^ k := by
    rw [hek, pow_succ, pow_mul]
    ring
  unfold eval powFrob
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow]
  rw [add_pow_char_pow, mul_pow, hye, hy]
  ring

end Frobenius

end CFunc

end FormalDerivativeRiemann
