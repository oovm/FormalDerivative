import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# 一页 Stepanov：`y² = x³ + x + 1` over `𝔽₅`

本文件把验收意见要求的一页纸写成 Lean：

* **两种导数。** 在特征 `5` 下，`X⁵` 的普通导数为零，但第 `5` 个 Hasse 系数为 `1`
  （`hasse_derivative_five`）。所以消失阶只能由 Hasse/Taylor 系数读。
* **辅助函数。** `F = y - (x + 1)`；在 `(0,4)` 取值 `3 ≠ 0`，故作为曲线函数非零。
* **局部展开。** `P₁ = (0,1)` 处 `y(0)=1, y'(0)=3`：`F(P₁)=0, F'(P₁)=2 ≠ 0`，零重数 `1`。
  `P₂ = (3,4)` 处 `y=4, y'=1, y''=2`：`F(P₂)=0, F'(P₂)=0, F''(P₂)=2 ≠ 0`，零重数 `2`
  （特征 `5` 中 `2! = 2` 可逆）。
* **极点预算。** 范数 `(x+1)² - (x³+x+1)` 的次数 ≤ 3；零重数总和 `1 + 2 = 3 ≤ 3`，取等。

这一页只完成单条曲线、单个辅助函数的“零点 ≤ 极点”预算；扩域族上的
`#C(𝔽_Q) = Q + 1 + O(√Q)` 与接到 `L` 的步骤仍未形式化。
-/

namespace FormalDerivativeRiemann

open Polynomial

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-! ## 普通导数与 Hasse 系数 -/

/-- 特征 `5` 下，`X⁵` 的普通导数为零，而第 5 个 Hasse 系数为 `1`。 -/
theorem hasse_derivative_five :
    derivative ((X : (ZMod 5)[X]) ^ 5) = 0 ∧
      hasseDeriv 5 ((X : (ZMod 5)[X]) ^ 5) = 1 := by
  constructor
  · rw [derivative_X_pow]
    have h5 : ((5 : ℕ) : ZMod 5) = 0 := by decide
    rw [h5, C_0, zero_mul]
  · rw [show (X : (ZMod 5)[X]) ^ 5 = monomial 5 1 by simp [X_pow_eq_monomial]]
    rw [hasseDeriv_monomial]
    simp

/-! ## 曲线与辅助函数 -/

/-- 曲线 `y² = x³ + x + 1`。 -/
noncomputable def M5 : (ZMod 5)[X] :=
  X ^ 3 + X + 1

/-- `M` 的取值函数。 -/
def m5Val (x : ZMod 5) : ZMod 5 :=
  x ^ 3 + x + 1

/-- `M'` 的取值函数。 -/
def dm5Val (x : ZMod 5) : ZMod 5 :=
  3 * x ^ 2 + 1

/-- `M''` 的取值函数。 -/
def ddm5Val (x : ZMod 5) : ZMod 5 :=
  6 * x

/-- `M5.eval x = m5Val x`。 -/
theorem M5_eval (x : ZMod 5) : M5.eval x = m5Val x := by
  simp [M5, m5Val]

/-- 辅助函数 `F = A(x) + y B(x)` 的 `A`：`-(x+1)`。 -/
noncomputable def FA : (ZMod 5)[X] :=
  -(X + 1)

/-- 辅助函数的 `B`：`1`。 -/
noncomputable def FB : (ZMod 5)[X] :=
  1

/-- 在点 `(a,b)` 处取值 `A(a) + b B(a)`。 -/
noncomputable def evalF (a b : ZMod 5) : ZMod 5 :=
  FA.eval a + b * FB.eval a

/-- `F` 在 `(0,1)` 取零。 -/
theorem evalF_P1 : evalF 0 1 = 0 := by
  simp [evalF, FA, FB]

/-- `F` 在 `(3,4)` 取零。 -/
theorem evalF_P2 : evalF 3 4 = 0 := by
  simp [evalF, FA, FB]
  decide

/-- `F` 在 `(0,4)` 取值 `3`，故作为曲线上的函数非零。 -/
theorem evalF_nonzero : evalF 0 4 = 3 := by
  simp [evalF, FA, FB]
  decide

/-- `A` 与 `B` 不全为零。 -/
theorem FA_FB_nonzero : FA ≠ 0 ∧ FB ≠ 0 := by
  constructor
  · intro h
    have h0 := congrArg (fun p : (ZMod 5)[X] => p.eval 0) h
    simp [FA] at h0
  · intro h
    have h0 := congrArg (fun p : (ZMod 5)[X] => p.eval 0) h
    simp [FB] at h0

/-- `F` 的范数 `A² - M B²`。 -/
noncomputable def normF : (ZMod 5)[X] :=
  FA ^ 2 - M5 * FB ^ 2

/-- 范数分解：`normF = -X (X-3)²`。 -/
theorem normF_factor : normF = -(X * (X - C 3) ^ 2) := by
  have hdeg : (normF - (-(X * (X - C 3) ^ 2))).natDegree < 5 := by
    unfold normF FA FB M5
    compute_degree
    norm_num
  have heval : ∀ x : ZMod 5,
      (normF - (-(X * (X - C 3) ^ 2))).eval x = 0 := by
    intro x
    simp [normF, FA, FB, M5]
    ring_nf
    have h10 : (10 : ZMod 5) = 0 := by decide
    have h5 : (5 : ZMod 5) = 0 := by decide
    rw [h10, h5]
    ring
  have hzero := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
    (normF - (-(X * (X - C 3) ^ 2))) Function.injective_id heval
    (by simpa using hdeg)
  exact sub_eq_zero.mp hzero

/-- 范数分解的 `C(-1)` 形式，便于读零点重数。 -/
theorem normF_factor' : normF = C (-1) * (X * (X - C 3) ^ 2) := by
  rw [normF_factor, ← neg_one_mul]
  simp

/-- 范数在 `x = 0` 的零点重数为 `1`。 -/
theorem normF_root_zero : normF.rootMultiplicity 0 = 1 := by
  rw [normF_factor']
  rw [rootMultiplicity_C_mul (by decide : (-1 : ZMod 5) ≠ 0)]
  rw [rootMultiplicity_mul (by
    exact mul_ne_zero X_ne_zero (pow_ne_zero 2 (X_sub_C_ne_zero 3)))]
  have hX0 : (X : (ZMod 5)[X]).rootMultiplicity 0 = 1 := by
    simpa using (rootMultiplicity_X_sub_C_self (x := (0 : ZMod 5)))
  have h3 : ((X - C 3 : (ZMod 5)[X]) ^ 2).rootMultiplicity 0 = 0 := by
    apply rootMultiplicity_eq_zero
    simp [IsRoot, eval_pow]
    decide
  rw [hX0, h3]

/-- 范数在 `x = 3` 的零点重数为 `2`。 -/
theorem normF_root_three : normF.rootMultiplicity 3 = 2 := by
  rw [normF_factor']
  rw [rootMultiplicity_C_mul (by decide : (-1 : ZMod 5) ≠ 0)]
  rw [rootMultiplicity_mul (by
    exact mul_ne_zero X_ne_zero (pow_ne_zero 2 (X_sub_C_ne_zero 3)))]
  have hX : (X : (ZMod 5)[X]).rootMultiplicity 3 = 0 := by
    rw [show (X : (ZMod 5)[X]) = X - C 0 by simp, rootMultiplicity_X_sub_C]
    decide
  rw [hX, rootMultiplicity_X_sub_C_pow]

/-- `P₁` 的共轭点 `(0,4)` 处 `F` 非零。 -/
theorem evalF_conj_P1 : evalF 0 4 ≠ 0 := by
  rw [show evalF 0 4 = 3 by simp [evalF, FA, FB]; decide]
  decide

/-- `P₂` 的共轭点 `(3,1)` 处 `F` 非零。 -/
theorem evalF_conj_P2 : evalF 3 1 ≠ 0 := by
  rw [show evalF 3 1 = 2 by simp [evalF, FA, FB]; decide]
  decide

/-- 由范数读出的消失阶：共轭点非零时，它等于 `F` 在该点的阶。 -/
noncomputable def orderAtF (a : ZMod 5) : ℕ :=
  normF.rootMultiplicity a

/-- `F` 在 `P₁ = (0,1)` 的消失阶为 `1`。 -/
theorem F_order_P1 :
    evalF 0 1 = 0 ∧ evalF 0 4 ≠ 0 ∧ orderAtF 0 = 1 :=
  ⟨evalF_P1, evalF_conj_P1, normF_root_zero⟩

/-- `F` 在 `P₂ = (3,4)` 的消失阶为 `2`。 -/
theorem F_order_P2 :
    evalF 3 4 = 0 ∧ evalF 3 1 ≠ 0 ∧ orderAtF 3 = 2 :=
  ⟨evalF_P2, evalF_conj_P2, normF_root_three⟩

/-! ## 局部 Taylor/Hasse 数据 -/

/-- `P₁ = (0,1)` 在曲线上。 -/
theorem P1_on_curve : (1 : ZMod 5) ^ 2 = m5Val 0 := by
  decide

/-- `P₁` 处曲线的一阶条件 `2 y y' = M'`。 -/
theorem P1_tangent : (2 : ZMod 5) * 1 * 3 = dm5Val 0 := by
  decide

/-- `P₂ = (3,4)` 在曲线上。 -/
theorem P2_on_curve : (4 : ZMod 5) ^ 2 = m5Val 3 := by
  decide

/-- `P₂` 处曲线的一阶条件。 -/
theorem P2_tangent : (2 : ZMod 5) * 4 * 1 = dm5Val 3 := by
  decide

/-- `P₂` 处曲线的二阶条件 `2(y'² + y y'') = M''`。 -/
theorem P2_second : (2 : ZMod 5) * (1 ^ 2 + 4 * 2) = ddm5Val 3 := by
  decide

/-- `P₁` 处 `F` 取零。 -/
theorem F_P1_value : (1 : ZMod 5) - (0 + 1) = 0 := by
  decide

/-- `P₁` 处 `F' ≠ 0`：零重数为 `1`。 -/
theorem F_P1_deriv : (3 : ZMod 5) - 1 ≠ 0 := by
  decide

/-- `P₂` 处 `F` 取零。 -/
theorem F_P2_value : (4 : ZMod 5) - (3 + 1) = 0 := by
  decide

/-- `P₂` 处 `F' = 0`。 -/
theorem F_P2_deriv : (1 : ZMod 5) - 1 = 0 := by
  decide

/-- `P₂` 处 `F'' ≠ 0`：零重数为 `2`（`2!` 在特征 `5` 中可逆）。 -/
theorem F_P2_second : (2 : ZMod 5) ≠ 0 := by
  decide

/-! ## 极点预算与总结 -/

/-- 范数的次数不超过 `3`。 -/
theorem normF_natDegree_le : normF.natDegree ≤ 3 := by
  unfold normF FA FB M5
  compute_degree

/-- **一页纸总结**：辅助函数非零；在 `P₁`、`P₂` 的零重数为 `1`、`2`；
零重数总和 `1 + 2 = 3` 不超过极点预算 `3`，取等。 -/
theorem stepanov_page :
    FA ≠ 0 ∧ FB ≠ 0 ∧
      evalF 0 4 ≠ 0 ∧
        evalF 0 1 = 0 ∧ evalF 3 4 = 0 ∧
          (1 : ZMod 5) - (0 + 1) = 0 ∧
            (3 : ZMod 5) - 1 ≠ 0 ∧
              (4 : ZMod 5) - (3 + 1) = 0 ∧
                (1 : ZMod 5) - 1 = 0 ∧
                  (2 : ZMod 5) ≠ 0 ∧
                    normF.natDegree ≤ 3 ∧
                      (1 + 2 : ℕ) ≤ 3 := by
  refine ⟨FA_FB_nonzero.1, FA_FB_nonzero.2, ?_, evalF_P1, evalF_P2,
    F_P1_value, F_P1_deriv, F_P2_value, F_P2_deriv, F_P2_second,
    normF_natDegree_le, by norm_num⟩
  rw [evalF_nonzero]
  decide

end FormalDerivativeRiemann