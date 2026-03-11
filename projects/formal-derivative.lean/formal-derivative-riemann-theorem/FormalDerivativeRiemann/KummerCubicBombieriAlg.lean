import FormalDerivativeRiemann.KummerCubicBombieriBase

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# `y³ = D(x)` 的函数运算与极点阶上界（逻辑块 S8b-2a）

在 `KummerCubicBombieriBase` 的模型 `u = A + yB + y²C` 上加入：

* `add`、`neg`、`smul`、`mul`（按 `y³ = D` 化简的显式公式）；
* `eval_add/neg/smul/mul`：`eval` 在曲线点上是环同态；
* `normPoly_smul`、`normPoly_mul`：范数对纯量乘与乘法兼容；
* `poleOrder_smul_le`、`poleOrder_mul_le`：极点阶的次可加性。

`poleOrder_add_le` 与 Frobenius 扭幂留到下一块（需要分量次数的下界）。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {F : Type*} [Field F]

namespace CFunc3

variable {D : F[X]}

/-- 加法。 -/
noncomputable def add (u v : CFunc3 D) : CFunc3 D :=
  ⟨u.A + v.A, u.B + v.B, u.C + v.C⟩

/-- 取负。 -/
noncomputable def neg (u : CFunc3 D) : CFunc3 D :=
  ⟨-u.A, -u.B, -u.C⟩

/-- 纯量乘法。 -/
noncomputable def smul (c : F) (u : CFunc3 D) : CFunc3 D :=
  ⟨Polynomial.C c * u.A, Polynomial.C c * u.B, Polynomial.C c * u.C⟩

/-- 乘法（按 `y³ = D` 化简）：
`(A + yB + y²C)(A' + yB' + y²C')`
` = (AA' + D(BC' + CB')) + y(AB' + BA' + DCC') + y²(AC' + BB' + CA')`。 -/
noncomputable def mul (u v : CFunc3 D) : CFunc3 D :=
  ⟨u.A * v.A + D * (u.B * v.C + u.C * v.B),
   u.A * v.B + u.B * v.A + D * u.C * v.C,
   u.A * v.C + u.B * v.B + u.C * v.A⟩

@[simp] theorem add_A (u v : CFunc3 D) : (add u v).A = u.A + v.A := rfl

@[simp] theorem add_B (u v : CFunc3 D) : (add u v).B = u.B + v.B := rfl

@[simp] theorem add_C (u v : CFunc3 D) : (add u v).C = u.C + v.C := rfl

@[simp] theorem neg_A (u : CFunc3 D) : (neg u).A = -u.A := rfl

@[simp] theorem neg_B (u : CFunc3 D) : (neg u).B = -u.B := rfl

@[simp] theorem neg_C (u : CFunc3 D) : (neg u).C = -u.C := rfl

@[simp] theorem smul_A (c : F) (u : CFunc3 D) : (smul c u).A = Polynomial.C c * u.A := rfl

@[simp] theorem smul_B (c : F) (u : CFunc3 D) : (smul c u).B = Polynomial.C c * u.B := rfl

@[simp] theorem smul_C (c : F) (u : CFunc3 D) : (smul c u).C = Polynomial.C c * u.C := rfl

@[simp] theorem mul_A (u v : CFunc3 D) :
    (mul u v).A = u.A * v.A + D * (u.B * v.C + u.C * v.B) := rfl

@[simp] theorem mul_B (u v : CFunc3 D) :
    (mul u v).B = u.A * v.B + u.B * v.A + D * u.C * v.C := rfl

@[simp] theorem mul_C (u v : CFunc3 D) :
    (mul u v).C = u.A * v.C + u.B * v.B + u.C * v.A := rfl

/-! ## 求值同态 -/

theorem eval_add (u v : CFunc3 D) (x y : F) :
    eval (add u v) x y = eval u x y + eval v x y := by
  simp only [eval, add, Polynomial.eval_add]
  ring

theorem eval_neg (u : CFunc3 D) (x y : F) :
    eval (neg u) x y = -eval u x y := by
  simp only [eval, neg, Polynomial.eval_neg]
  ring

theorem eval_smul (c : F) (u : CFunc3 D) (x y : F) :
    eval (smul c u) x y = c * eval u x y := by
  simp only [eval, smul, Polynomial.eval_mul, Polynomial.eval_C]
  ring

/-- 求值在曲线点处对乘法同态。 -/
theorem eval_mul (u v : CFunc3 D) (x y : F) (hy : y ^ 3 = D.eval x) :
    eval (mul u v) x y = eval u x y * eval v x y := by
  simp only [eval, mul, Polynomial.eval_add, Polynomial.eval_mul]
  linear_combination -((u.B.eval x * v.C.eval x + u.C.eval x * v.B.eval x
    + y * u.C.eval x * v.C.eval x)) * hy

/-! ## 范数与极点阶 -/

/-- 范数对纯量乘：`Norm(c·u) = c³·Norm(u)`。 -/
theorem normPoly_smul (c : F) (u : CFunc3 D) :
    normPoly (smul c u) = Polynomial.C (c ^ 3) * normPoly u := by
  unfold normPoly smul
  rw [Polynomial.C_pow]
  ring

/-- 范数的乘法性。 -/
theorem normPoly_mul (u v : CFunc3 D) :
    normPoly (mul u v) = normPoly u * normPoly v := by
  unfold normPoly mul
  ring

/-- 极点阶对纯量乘的次可加性。 -/
theorem poleOrder_smul_le (c : F) (u : CFunc3 D) :
    poleOrder (smul c u) ≤ poleOrder u := by
  rw [poleOrder, normPoly_smul, poleOrder]
  exact Polynomial.natDegree_C_mul_le (c ^ 3) (normPoly u)

/-- **极点阶的乘法上界**：`poleOrder(uv) ≤ poleOrder u + poleOrder v`。 -/
theorem poleOrder_mul_le (u v : CFunc3 D) :
    poleOrder (mul u v) ≤ poleOrder u + poleOrder v := by
  rw [poleOrder, normPoly_mul]
  exact Polynomial.natDegree_mul_le

/-! ## 极点阶的下界：分量次数控制 -/

/-- 交叉项的次数上界：`≤ 4 + deg A + deg B + deg C`。 -/
theorem natDegree_cross_le (hD : D.natDegree = 4) (u : CFunc3 D) :
    (3 * D * u.A * u.B * u.C).natDegree
      ≤ 4 + u.A.natDegree + u.B.natDegree + u.C.natDegree := by
  calc (3 * D * u.A * u.B * u.C).natDegree
      ≤ (3 * D * u.A * u.B).natDegree + u.C.natDegree := Polynomial.natDegree_mul_le
    _ ≤ ((3 * D * u.A).natDegree + u.B.natDegree) + u.C.natDegree := by
        have := Polynomial.natDegree_mul_le (p := 3 * D * u.A) (q := u.B)
        omega
    _ ≤ (((3 : F[X]) * D).natDegree + u.A.natDegree) + u.B.natDegree + u.C.natDegree := by
        have := Polynomial.natDegree_mul_le (p := (3 : F[X]) * D) (q := u.A)
        omega
    _ ≤ ((D.natDegree + u.A.natDegree) + u.B.natDegree) + u.C.natDegree := by
        have := Polynomial.natDegree_mul_le (p := (3 : F[X])) (q := D)
        have h3 : ((3 : F[X])).natDegree = 0 := by simp
        omega
    _ = 4 + u.A.natDegree + u.B.natDegree + u.C.natDegree := by rw [hD]

/-- 三个分量都非零时，`poleOrder` 等于三个加权次数的最大值。 -/
theorem poleOrder_eq_max_of_ne (hD : D.natDegree = 4) {u : CFunc3 D}
    (hA : u.A ≠ 0) (hB : u.B ≠ 0) (hC : u.C ≠ 0) :
    poleOrder u = max (3 * u.A.natDegree)
      (max (4 + 3 * u.B.natDegree) (8 + 3 * u.C.natDegree)) := by
  have h1 : (u.A ^ 3).natDegree = 3 * u.A.natDegree := natDegree_cube hA
  have h2 : (D * u.B ^ 3).natDegree = 4 + 3 * u.B.natDegree :=
    natDegree_D_mul_cube hD hB
  have h3 : (D ^ 2 * u.C ^ 3).natDegree = 8 + 3 * u.C.natDegree :=
    natDegree_D_sq_mul_cube hD hC
  have h12 : (u.A ^ 3).natDegree ≠ (D * u.B ^ 3).natDegree := by rw [h1, h2]; omega
  have h13 : (u.A ^ 3).natDegree ≠ (D ^ 2 * u.C ^ 3).natDegree := by rw [h1, h3]; omega
  have h23 : (D * u.B ^ 3).natDegree ≠ (D ^ 2 * u.C ^ 3).natDegree := by rw [h2, h3]; omega
  have hdiag : (u.A ^ 3 + D * u.B ^ 3 + D ^ 2 * u.C ^ 3).natDegree
      = max (3 * u.A.natDegree)
          (max (4 + 3 * u.B.natDegree) (8 + 3 * u.C.natDegree)) := by
    rw [natDegree_add_three_eq_max h12 h13 h23, h1, h2, h3]
  have hlt : (3 * D * u.A * u.B * u.C).natDegree
      < (u.A ^ 3 + D * u.B ^ 3 + D ^ 2 * u.C ^ 3).natDegree := by
    rw [hdiag]
    exact lt_of_le_of_lt (natDegree_cross_le hD u) (cross_degree_lt _ _ _)
  rw [poleOrder, normPoly, Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, hdiag]

/-- **`A` 分量的次数下界**：`3·deg A ≤ poleOrder u`。 -/
theorem three_mul_natDegree_le_poleOrder (hD : D.natDegree = 4) (u : CFunc3 D) :
    3 * u.A.natDegree ≤ poleOrder u := by
  by_cases hA : u.A = 0
  · simp [hA]
  · by_cases hB : u.B = 0
    · by_cases hC : u.C = 0
      · have hnorm : normPoly u = u.A ^ 3 := by simp [normPoly, hB, hC]
        rw [poleOrder, hnorm, natDegree_cube hA]
      · have hnorm : normPoly u = u.A ^ 3 + D ^ 2 * u.C ^ 3 := by simp [normPoly, hB]
        have hne : (u.A ^ 3).natDegree ≠ (D ^ 2 * u.C ^ 3).natDegree := by
          rw [natDegree_cube hA, natDegree_D_sq_mul_cube hD hC]; omega
        have hmax : (u.A ^ 3 + D ^ 2 * u.C ^ 3).natDegree
            = max (3 * u.A.natDegree) (8 + 3 * u.C.natDegree) := by
          rw [natDegree_add_eq_max_of_ne hne,
            natDegree_cube hA, natDegree_D_sq_mul_cube hD hC]
        rw [poleOrder, hnorm, hmax]
        exact le_max_left _ _
    · by_cases hC : u.C = 0
      · have hnorm : normPoly u = u.A ^ 3 + D * u.B ^ 3 := by simp [normPoly, hC]
        have hne : (u.A ^ 3).natDegree ≠ (D * u.B ^ 3).natDegree := by
          rw [natDegree_cube hA, natDegree_D_mul_cube hD hB]; omega
        have hmax : (u.A ^ 3 + D * u.B ^ 3).natDegree
            = max (3 * u.A.natDegree) (4 + 3 * u.B.natDegree) := by
          rw [natDegree_add_eq_max_of_ne hne,
            natDegree_cube hA, natDegree_D_mul_cube hD hB]
        rw [poleOrder, hnorm, hmax]
        exact le_max_left _ _
      · rw [poleOrder_eq_max_of_ne hD hA hB hC]
        exact le_max_left _ _

/-- **`B` 分量的次数下界**（`B ≠ 0`）：`4 + 3·deg B ≤ poleOrder u`。 -/
theorem four_add_three_mul_natDegree_le_poleOrder (hD : D.natDegree = 4)
    {u : CFunc3 D} (hB : u.B ≠ 0) :
    4 + 3 * u.B.natDegree ≤ poleOrder u := by
  by_cases hA : u.A = 0
  · by_cases hC : u.C = 0
    · have hnorm : normPoly u = D * u.B ^ 3 := by simp [normPoly, hA, hC]
      rw [poleOrder, hnorm, natDegree_D_mul_cube hD hB]
    · have hnorm : normPoly u = D * u.B ^ 3 + D ^ 2 * u.C ^ 3 := by
        simp [normPoly, hA]
      have hne : (D * u.B ^ 3).natDegree ≠ (D ^ 2 * u.C ^ 3).natDegree := by
        rw [natDegree_D_mul_cube hD hB, natDegree_D_sq_mul_cube hD hC]; omega
      have hmax : (D * u.B ^ 3 + D ^ 2 * u.C ^ 3).natDegree
          = max (4 + 3 * u.B.natDegree) (8 + 3 * u.C.natDegree) := by
        rw [natDegree_add_eq_max_of_ne hne,
          natDegree_D_mul_cube hD hB, natDegree_D_sq_mul_cube hD hC]
      rw [poleOrder, hnorm, hmax]
      exact le_max_left _ _
  · by_cases hC : u.C = 0
    · have hnorm : normPoly u = u.A ^ 3 + D * u.B ^ 3 := by simp [normPoly, hC]
      have hne : (u.A ^ 3).natDegree ≠ (D * u.B ^ 3).natDegree := by
        rw [natDegree_cube hA, natDegree_D_mul_cube hD hB]; omega
      have hmax : (u.A ^ 3 + D * u.B ^ 3).natDegree
          = max (3 * u.A.natDegree) (4 + 3 * u.B.natDegree) := by
        rw [natDegree_add_eq_max_of_ne hne,
          natDegree_cube hA, natDegree_D_mul_cube hD hB]
      rw [poleOrder, hnorm, hmax]
      exact le_max_right _ _
    · rw [poleOrder_eq_max_of_ne hD hA hB hC]
      exact le_trans (le_max_left (4 + 3 * u.B.natDegree) (8 + 3 * u.C.natDegree))
        (le_max_right (3 * u.A.natDegree)
          (max (4 + 3 * u.B.natDegree) (8 + 3 * u.C.natDegree)))

/-- **`C` 分量的次数下界**（`C ≠ 0`）：`8 + 3·deg C ≤ poleOrder u`。 -/
theorem eight_add_three_mul_natDegree_le_poleOrder (hD : D.natDegree = 4)
    {u : CFunc3 D} (hC : u.C ≠ 0) :
    8 + 3 * u.C.natDegree ≤ poleOrder u := by
  by_cases hA : u.A = 0
  · by_cases hB : u.B = 0
    · have hnorm : normPoly u = D ^ 2 * u.C ^ 3 := by simp [normPoly, hA, hB]
      rw [poleOrder, hnorm, natDegree_D_sq_mul_cube hD hC]
    · have hnorm : normPoly u = D * u.B ^ 3 + D ^ 2 * u.C ^ 3 := by
        simp [normPoly, hA]
      have hne : (D * u.B ^ 3).natDegree ≠ (D ^ 2 * u.C ^ 3).natDegree := by
        rw [natDegree_D_mul_cube hD hB, natDegree_D_sq_mul_cube hD hC]; omega
      have hmax : (D * u.B ^ 3 + D ^ 2 * u.C ^ 3).natDegree
          = max (4 + 3 * u.B.natDegree) (8 + 3 * u.C.natDegree) := by
        rw [natDegree_add_eq_max_of_ne hne,
          natDegree_D_mul_cube hD hB, natDegree_D_sq_mul_cube hD hC]
      rw [poleOrder, hnorm, hmax]
      exact le_max_right _ _
  · by_cases hB : u.B = 0
    · have hnorm : normPoly u = u.A ^ 3 + D ^ 2 * u.C ^ 3 := by simp [normPoly, hB]
      have hne : (u.A ^ 3).natDegree ≠ (D ^ 2 * u.C ^ 3).natDegree := by
        rw [natDegree_cube hA, natDegree_D_sq_mul_cube hD hC]; omega
      have hmax : (u.A ^ 3 + D ^ 2 * u.C ^ 3).natDegree
          = max (3 * u.A.natDegree) (8 + 3 * u.C.natDegree) := by
        rw [natDegree_add_eq_max_of_ne hne,
          natDegree_cube hA, natDegree_D_sq_mul_cube hD hC]
      rw [poleOrder, hnorm, hmax]
      exact le_max_right _ _
    · rw [poleOrder_eq_max_of_ne hD hA hB hC]
      exact le_trans (le_max_right (4 + 3 * u.B.natDegree) (8 + 3 * u.C.natDegree))
        (le_max_right (3 * u.A.natDegree)
          (max (4 + 3 * u.B.natDegree) (8 + 3 * u.C.natDegree)))

/-! ## 范数的加法展开与极点阶加法上界 -/

/-- 三因子乘积的次数上界。 -/
theorem natDegree_mul_three_le (p q r : F[X]) :
    (p * q * r).natDegree ≤ p.natDegree + q.natDegree + r.natDegree := by
  calc (p * q * r).natDegree ≤ (p * q).natDegree + r.natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ (p.natDegree + q.natDegree) + r.natDegree := by
        have := Polynomial.natDegree_mul_le (p := p) (q := q)
        omega

/-- 四因子乘积的次数上界。 -/
theorem natDegree_mul_four_le (p q r s : F[X]) :
    (p * q * r * s).natDegree ≤ p.natDegree + q.natDegree + r.natDegree + s.natDegree := by
  calc (p * q * r * s).natDegree ≤ (p * q * r).natDegree + s.natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ (p.natDegree + q.natDegree + r.natDegree) + s.natDegree := by
        have := natDegree_mul_three_le p q r
        omega

/-- `(3·D)` 的次数不超过 `4`。 -/
theorem natDegree_three_mul_D_le (hD : D.natDegree = 4) :
    ((3 : F[X]) * D).natDegree ≤ 4 := by
  calc ((3 : F[X]) * D).natDegree ≤ ((3 : F[X])).natDegree + D.natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ 4 := by
        have h3 : ((3 : F[X])).natDegree = 0 := by simp
        omega

/-- `(3·D²)` 的次数不超过 `8`。 -/
theorem natDegree_three_mul_D_sq_le (hD : D.natDegree = 4) :
    ((3 : F[X]) * D ^ 2).natDegree ≤ 8 := by
  calc ((3 : F[X]) * D ^ 2).natDegree ≤ ((3 : F[X])).natDegree + (D ^ 2).natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ 8 := by
        have h3 : ((3 : F[X])).natDegree = 0 := by simp
        have h2 : (D ^ 2).natDegree ≤ 2 * D.natDegree := Polynomial.natDegree_pow_le
        omega

/-- 范数的加法展开（极化恒等式）。 -/
theorem normPoly_add (u v : CFunc3 D) :
    normPoly (add u v) = normPoly u + normPoly v
      + (3 * u.A ^ 2 * v.A + 3 * u.A * v.A ^ 2
          + 3 * D * u.B ^ 2 * v.B + 3 * D * v.B ^ 2 * u.B
          + 3 * D ^ 2 * u.C ^ 2 * v.C + 3 * D ^ 2 * v.C ^ 2 * u.C
          - (3 * D * u.A * v.B * v.C + 3 * D * v.A * u.B * v.C
              + 3 * D * v.A * v.B * u.C + 3 * D * u.A * u.B * v.C
              + 3 * D * u.A * v.B * u.C + 3 * D * v.A * u.B * u.C)) := by
  unfold normPoly add
  ring

/-- **极点阶的加法上界**：`poleOrder(u+v) ≤ max (poleOrder u) (poleOrder v)`。 -/
theorem poleOrder_add_le (hD : D.natDegree = 4) (u v : CFunc3 D) :
    poleOrder (add u v) ≤ max (poleOrder u) (poleOrder v) := by
  set M := max (poleOrder u) (poleOrder v) with hM
  have huA : 3 * u.A.natDegree ≤ M :=
    (three_mul_natDegree_le_poleOrder hD u).trans (le_max_left _ _)
  have hvA : 3 * v.A.natDegree ≤ M :=
    (three_mul_natDegree_le_poleOrder hD v).trans (le_max_right _ _)
  have huB : u.B = 0 ∨ 4 + 3 * u.B.natDegree ≤ M := by
    by_cases h : u.B = 0
    · exact Or.inl h
    · exact Or.inr ((four_add_three_mul_natDegree_le_poleOrder hD h).trans
        (le_max_left _ _))
  have hvB : v.B = 0 ∨ 4 + 3 * v.B.natDegree ≤ M := by
    by_cases h : v.B = 0
    · exact Or.inl h
    · exact Or.inr ((four_add_three_mul_natDegree_le_poleOrder hD h).trans
        (le_max_right _ _))
  have huC : u.C = 0 ∨ 8 + 3 * u.C.natDegree ≤ M := by
    by_cases h : u.C = 0
    · exact Or.inl h
    · exact Or.inr ((eight_add_three_mul_natDegree_le_poleOrder hD h).trans
        (le_max_left _ _))
  have hvC : v.C = 0 ∨ 8 + 3 * v.C.natDegree ≤ M := by
    by_cases h : v.C = 0
    · exact Or.inl h
    · exact Or.inr ((eight_add_three_mul_natDegree_le_poleOrder hD h).trans
        (le_max_right _ _))
  have ht1 : (3 * u.A ^ 2 * v.A).natDegree ≤ M := by
    have hdeg : (3 * u.A ^ 2 * v.A).natDegree ≤ 2 * u.A.natDegree + v.A.natDegree := by
      have h := natDegree_mul_three_le (3 : F[X]) (u.A ^ 2) v.A
      have h3 : ((3 : F[X])).natDegree = 0 := by simp
      have h2 : (u.A ^ 2).natDegree ≤ 2 * u.A.natDegree := Polynomial.natDegree_pow_le
      omega
    rcases le_total u.A.natDegree v.A.natDegree with h | h <;> omega
  have ht2 : (3 * u.A * v.A ^ 2).natDegree ≤ M := by
    have hdeg : (3 * u.A * v.A ^ 2).natDegree ≤ u.A.natDegree + 2 * v.A.natDegree := by
      have h := natDegree_mul_three_le (3 : F[X]) u.A (v.A ^ 2)
      have h3 : ((3 : F[X])).natDegree = 0 := by simp
      have h2 : (v.A ^ 2).natDegree ≤ 2 * v.A.natDegree := Polynomial.natDegree_pow_le
      omega
    rcases le_total u.A.natDegree v.A.natDegree with h | h <;> omega
  have ht3 : (3 * D * u.B ^ 2 * v.B).natDegree ≤ M := by
    rcases huB with hB | hB
    · simp [hB]
    · rcases hvB with hB' | hB'
      · simp [hB']
      · have hdeg : (3 * D * u.B ^ 2 * v.B).natDegree
            ≤ 4 + 2 * u.B.natDegree + v.B.natDegree := by
          have h := natDegree_mul_three_le (3 * D : F[X]) (u.B ^ 2) v.B
          have hD3 := natDegree_three_mul_D_le (D := D) hD
          have h2 : (u.B ^ 2).natDegree ≤ 2 * u.B.natDegree :=
            Polynomial.natDegree_pow_le
          omega
        omega
  have ht4 : (3 * D * v.B ^ 2 * u.B).natDegree ≤ M := by
    rcases huB with hB | hB
    · simp [hB]
    · rcases hvB with hB' | hB'
      · simp [hB']
      · have hdeg : (3 * D * v.B ^ 2 * u.B).natDegree
            ≤ 4 + 2 * v.B.natDegree + u.B.natDegree := by
          have h := natDegree_mul_three_le (3 * D : F[X]) (v.B ^ 2) u.B
          have hD3 := natDegree_three_mul_D_le (D := D) hD
          have h2 : (v.B ^ 2).natDegree ≤ 2 * v.B.natDegree :=
            Polynomial.natDegree_pow_le
          omega
        omega
  have ht5 : (3 * D ^ 2 * u.C ^ 2 * v.C).natDegree ≤ M := by
    rcases huC with hC | hC
    · simp [hC]
    · rcases hvC with hC' | hC'
      · simp [hC']
      · have hdeg : (3 * D ^ 2 * u.C ^ 2 * v.C).natDegree
            ≤ 8 + 2 * u.C.natDegree + v.C.natDegree := by
          have h := natDegree_mul_three_le (3 * D ^ 2 : F[X]) (u.C ^ 2) v.C
          have hD3 := natDegree_three_mul_D_sq_le (D := D) hD
          have h2 : (u.C ^ 2).natDegree ≤ 2 * u.C.natDegree :=
            Polynomial.natDegree_pow_le
          omega
        omega
  have ht6 : (3 * D ^ 2 * v.C ^ 2 * u.C).natDegree ≤ M := by
    rcases huC with hC | hC
    · simp [hC]
    · rcases hvC with hC' | hC'
      · simp [hC']
      · have hdeg : (3 * D ^ 2 * v.C ^ 2 * u.C).natDegree
            ≤ 8 + 2 * v.C.natDegree + u.C.natDegree := by
          have h := natDegree_mul_three_le (3 * D ^ 2 : F[X]) (v.C ^ 2) u.C
          have hD3 := natDegree_three_mul_D_sq_le (D := D) hD
          have h2 : (v.C ^ 2).natDegree ≤ 2 * v.C.natDegree :=
            Polynomial.natDegree_pow_le
          omega
        omega
  have hs1 : (3 * D * u.A * v.B * v.C).natDegree ≤ M := by
    rcases hvB with hB | hB
    · simp [hB]
    · rcases hvC with hC | hC
      · simp [hC]
      · have hdeg : (3 * D * u.A * v.B * v.C).natDegree
            ≤ 4 + u.A.natDegree + v.B.natDegree + v.C.natDegree := by
          have h := natDegree_mul_four_le (3 * D : F[X]) u.A v.B v.C
          have hD3 := natDegree_three_mul_D_le (D := D) hD
          omega
        omega
  have hs2 : (3 * D * v.A * u.B * v.C).natDegree ≤ M := by
    rcases huB with hB | hB
    · simp [hB]
    · rcases hvC with hC | hC
      · simp [hC]
      · have hdeg : (3 * D * v.A * u.B * v.C).natDegree
            ≤ 4 + v.A.natDegree + u.B.natDegree + v.C.natDegree := by
          have h := natDegree_mul_four_le (3 * D : F[X]) v.A u.B v.C
          have hD3 := natDegree_three_mul_D_le (D := D) hD
          omega
        omega
  have hs3 : (3 * D * v.A * v.B * u.C).natDegree ≤ M := by
    rcases hvB with hB | hB
    · simp [hB]
    · rcases huC with hC | hC
      · simp [hC]
      · have hdeg : (3 * D * v.A * v.B * u.C).natDegree
            ≤ 4 + v.A.natDegree + v.B.natDegree + u.C.natDegree := by
          have h := natDegree_mul_four_le (3 * D : F[X]) v.A v.B u.C
          have hD3 := natDegree_three_mul_D_le (D := D) hD
          omega
        omega
  have hs4 : (3 * D * u.A * u.B * v.C).natDegree ≤ M := by
    rcases huB with hB | hB
    · simp [hB]
    · rcases hvC with hC | hC
      · simp [hC]
      · have hdeg : (3 * D * u.A * u.B * v.C).natDegree
            ≤ 4 + u.A.natDegree + u.B.natDegree + v.C.natDegree := by
          have h := natDegree_mul_four_le (3 * D : F[X]) u.A u.B v.C
          have hD3 := natDegree_three_mul_D_le (D := D) hD
          omega
        omega
  have hs5 : (3 * D * u.A * v.B * u.C).natDegree ≤ M := by
    rcases hvB with hB | hB
    · simp [hB]
    · rcases huC with hC | hC
      · simp [hC]
      · have hdeg : (3 * D * u.A * v.B * u.C).natDegree
            ≤ 4 + u.A.natDegree + v.B.natDegree + u.C.natDegree := by
          have h := natDegree_mul_four_le (3 * D : F[X]) u.A v.B u.C
          have hD3 := natDegree_three_mul_D_le (D := D) hD
          omega
        omega
  have hs6 : (3 * D * v.A * u.B * u.C).natDegree ≤ M := by
    rcases huB with hB | hB
    · simp [hB]
    · rcases huC with hC | hC
      · simp [hC]
      · have hdeg : (3 * D * v.A * u.B * u.C).natDegree
            ≤ 4 + v.A.natDegree + u.B.natDegree + u.C.natDegree := by
          have h := natDegree_mul_four_le (3 * D : F[X]) v.A u.B u.C
          have hD3 := natDegree_three_mul_D_le (D := D) hD
          omega
        omega
  have hpos : (3 * u.A ^ 2 * v.A + 3 * u.A * v.A ^ 2
      + 3 * D * u.B ^ 2 * v.B + 3 * D * v.B ^ 2 * u.B
      + 3 * D ^ 2 * u.C ^ 2 * v.C + 3 * D ^ 2 * v.C ^ 2 * u.C).natDegree ≤ M := by
    have h5 : (3 * u.A ^ 2 * v.A + 3 * u.A * v.A ^ 2
        + 3 * D * u.B ^ 2 * v.B + 3 * D * v.B ^ 2 * u.B
        + 3 * D ^ 2 * u.C ^ 2 * v.C).natDegree ≤ M := by
      have h4 : (3 * u.A ^ 2 * v.A + 3 * u.A * v.A ^ 2
          + 3 * D * u.B ^ 2 * v.B + 3 * D * v.B ^ 2 * u.B).natDegree ≤ M := by
        have h3 : (3 * u.A ^ 2 * v.A + 3 * u.A * v.A ^ 2
            + 3 * D * u.B ^ 2 * v.B).natDegree ≤ M := by
          have h2 : (3 * u.A ^ 2 * v.A + 3 * u.A * v.A ^ 2).natDegree ≤ M :=
            (Polynomial.natDegree_add_le _ _).trans (max_le ht1 ht2)
          exact (Polynomial.natDegree_add_le _ _).trans (max_le h2 ht3)
        exact (Polynomial.natDegree_add_le _ _).trans (max_le h3 ht4)
      exact (Polynomial.natDegree_add_le _ _).trans (max_le h4 ht5)
    exact (Polynomial.natDegree_add_le _ _).trans (max_le h5 ht6)
  have hneg : (3 * D * u.A * v.B * v.C + 3 * D * v.A * u.B * v.C
      + 3 * D * v.A * v.B * u.C + 3 * D * u.A * u.B * v.C
      + 3 * D * u.A * v.B * u.C + 3 * D * v.A * u.B * u.C).natDegree ≤ M := by
    have h5 : (3 * D * u.A * v.B * v.C + 3 * D * v.A * u.B * v.C
        + 3 * D * v.A * v.B * u.C + 3 * D * u.A * u.B * v.C
        + 3 * D * u.A * v.B * u.C).natDegree ≤ M := by
      have h4 : (3 * D * u.A * v.B * v.C + 3 * D * v.A * u.B * v.C
          + 3 * D * v.A * v.B * u.C + 3 * D * u.A * u.B * v.C).natDegree ≤ M := by
        have h3 : (3 * D * u.A * v.B * v.C + 3 * D * v.A * u.B * v.C
            + 3 * D * v.A * v.B * u.C).natDegree ≤ M := by
          have h2 : (3 * D * u.A * v.B * v.C + 3 * D * v.A * u.B * v.C).natDegree ≤ M :=
            (Polynomial.natDegree_add_le _ _).trans (max_le hs1 hs2)
          exact (Polynomial.natDegree_add_le _ _).trans (max_le h2 hs3)
        exact (Polynomial.natDegree_add_le _ _).trans (max_le h3 hs4)
      exact (Polynomial.natDegree_add_le _ _).trans (max_le h4 hs5)
    exact (Polynomial.natDegree_add_le _ _).trans (max_le h5 hs6)
  have hR : (3 * u.A ^ 2 * v.A + 3 * u.A * v.A ^ 2
      + 3 * D * u.B ^ 2 * v.B + 3 * D * v.B ^ 2 * u.B
      + 3 * D ^ 2 * u.C ^ 2 * v.C + 3 * D ^ 2 * v.C ^ 2 * u.C
      - (3 * D * u.A * v.B * v.C + 3 * D * v.A * u.B * v.C
          + 3 * D * v.A * v.B * u.C + 3 * D * u.A * u.B * v.C
          + 3 * D * u.A * v.B * u.C + 3 * D * v.A * u.B * u.C)).natDegree ≤ M :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le hpos hneg)
  rw [poleOrder, normPoly_add]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ hR)
  exact (Polynomial.natDegree_add_le _ _).trans
    (max_le (le_max_left _ _) (le_max_right _ _))
end CFunc3

end FormalDerivativeRiemann
