import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Rename
import FormalDerivative.Relations.AdditiveDefect
import FormalDerivativeCollatz.Word

/-!
# 带标记的仿射表达与两种形式导数读数

固定分支词 `a_0, …, a_{r-1}`，把第 `i` 次「加一」暂写成形式变量 `U_i`：

    X_0 = X,      2 ^ a_i * X_{i+1} = 3 * X_i + U_i.

终点 `X_r` 是 `X, U_0, …, U_{r-1}` 的仿射形式
`c_r · X + Σ_j d_{r,j} · U_j`。`MarkedForm` 直接记录这两个系数族，`step` 就是
「先做一步 `X ↦ (3X + U_0)/2^a`，再接上尾部的仿射形式」的复合，正好对应上面的递推。

在这个形式表达上求偏导，得到两种读数：

* `markedForm_c`：`∂X_r/∂X = 3^r / 2^{S_r}`，只看见走了多少次奇数步、总共除掉多少个 2；
* `markedForm_d`：`∂X_r/∂U_j = 3^{r-1-j} / 2^{S_r - S_j}`，看见第 `j` 次加一在终点还占多少。

两种读数都不是整数轨道上的导子：`U_i` 只是形式标记，改变它并不声称整数仍走原分支。
标记的作用是让「加一的贡献」从总收缩率里分离出来，从而可以写成 `weight`。
-/

namespace FormalDerivativeCollatz

open MvPolynomial

/-! ## 标记仿射形式 -/

/-- 标记仿射形式 `c · X + Σ_j d_j · U_j`。 -/
structure MarkedForm (r : ℕ) where
  /-- `X` 的系数。 -/
  c : ℚ
  /-- 第 `j` 次加一的系数。 -/
  d : Fin r → ℚ

/-- 一步复合：关键词是顺序。先做 `X ↦ (3X + U_0)/2^a`，再接尾部形式 `f`。

于是 `U_0` 的系数要乘上尾部的 `X` 系数 `f.c`，而尾部的 `U_j` 顺延为 `U_{j+1}`。 -/
def MarkedForm.step {r : ℕ} (a : ℕ) (f : MarkedForm r) : MarkedForm (r + 1) where
  c := f.c * 3 / 2 ^ a
  d := Fin.cons (f.c / 2 ^ a) f.d

/-- 沿分支词逐次复合得到的标记仿射形式。 -/
def markedForm : (w : List ℕ) → MarkedForm w.length
  | [] => ⟨1, fun j => j.elim0⟩
  | a :: w => (markedForm w).step a

@[simp] theorem markedForm_nil_c : (markedForm []).c = 1 := rfl

@[simp] theorem markedForm_cons_c (a : ℕ) (w : List ℕ) :
    (markedForm (a :: w)).c = (markedForm w).c * 3 / 2 ^ a := rfl

/-- 第一读数：总收缩率 `3^r / 2^{S_r}`。 -/
theorem markedForm_c (w : List ℕ) :
    (markedForm w).c = (3 : ℚ) ^ w.length / (2 : ℚ) ^ w.sum := by
  induction w with
  | nil => norm_num
  | cons a w ih =>
      rw [markedForm_cons_c, ih, List.length_cons, List.sum_cons, pow_add, pow_succ]
      field_simp
      ring

/-- `step` 之后第 `0` 号加一系数：`c / 2^a`。 -/
@[simp] theorem markedForm_step_d_zero {r : ℕ} (a : ℕ) (f : MarkedForm r) :
    (f.step a).d 0 = f.c / 2 ^ a := rfl

/-- `step` 之后第 `j+1` 号加一系数：尾部第 `j` 号系数顺延。 -/
@[simp] theorem markedForm_step_d_succ {r : ℕ} (a : ℕ) (f : MarkedForm r) (j : Fin r) :
    (f.step a).d j.succ = f.d j := rfl

/-- 第二读数：第 `j` 次加一在终点占 `3^{r-1-j} / 2^{S_r - S_j}`。 -/
theorem markedForm_d (w : List ℕ) (j : Fin w.length) :
    (markedForm w).d j =
      (3 : ℚ) ^ (w.length - 1 - (j : ℕ)) / (2 : ℚ) ^ (w.sum - prefixSum w (j : ℕ)) := by
  induction w with
  | nil => exact j.elim0
  | cons a w ih =>
      cases j using Fin.cases with
      | zero =>
          rw [markedForm, markedForm_step_d_zero, markedForm_c]
          have hlen : (a :: w).length - 1 - ((0 : Fin ((a :: w).length)) : ℕ) = w.length := by
            have h1 : (a :: w).length = w.length + 1 := rfl
            have h2 : ((0 : Fin ((a :: w).length)) : ℕ) = 0 := rfl
            omega
          have hsum : (a :: w).sum - prefixSum (a :: w) ((0 : Fin ((a :: w).length)) : ℕ) =
              a + w.sum := by
            simp
          rw [hlen, hsum, pow_add]
          field_simp
          try ring
      | succ k =>
          rw [markedForm, markedForm_step_d_succ, ih k]
          have hlen : (a :: w).length - 1 - ((k.succ : Fin ((a :: w).length)) : ℕ) =
              w.length - 1 - (k : ℕ) := by
            have h1 : (a :: w).length = w.length + 1 := rfl
            have h2 : ((k.succ : Fin ((a :: w).length)) : ℕ) = (k : ℕ) + 1 := rfl
            omega
          have hsum : (a :: w).sum - prefixSum (a :: w) ((k.succ : Fin ((a :: w).length)) : ℕ) =
              w.sum - prefixSum w (k : ℕ) := by
            have h2 : ((k.succ : Fin ((a :: w).length)) : ℕ) = (k : ℕ) + 1 := rfl
            rw [h2, prefixSum_cons_succ]
            have h3 : (a :: w).sum = a + w.sum := rfl
            rw [h3, Nat.add_sub_add_left]
          rw [hlen, hsum]

/-! ## 多项式与形式导数 -/

/-- 标记多项式：把仿射形式读成一元域上的多项式，`X` 为 0 号变量，`U_j` 为 `j+1` 号变量。 -/
noncomputable def markedPoly (w : List ℕ) : MvPolynomial (Fin (w.length + 1)) ℚ :=
  C (markedForm w).c * X 0 +
    ∑ j : Fin w.length, C ((markedForm w).d j) * X j.succ

/-- 形式偏导是加法导子：接上核心包的 `IsDerivation` 接口。 -/
theorem pderiv_isDerivation {n : ℕ} (i : Fin n) :
    FormalDerivative.IsDerivation
      (fun p : MvPolynomial (Fin n) ℚ => MvPolynomial.pderiv i p) where
  map_add := fun p q => map_add (MvPolynomial.pderiv i) p q
  map_mul := fun p q => MvPolynomial.pderiv_mul

/-- 对 `X` 的形式导数读数。 -/
theorem markedPoly_pderiv_x (w : List ℕ) :
    MvPolynomial.pderiv 0 (markedPoly w) =
      C ((3 : ℚ) ^ w.length / (2 : ℚ) ^ w.sum) := by
  unfold markedPoly
  rw [map_add (MvPolynomial.pderiv 0), MvPolynomial.pderiv_C_mul,
    MvPolynomial.pderiv_X_self, map_sum (MvPolynomial.pderiv 0)]
  have hsum : (∑ j : Fin w.length,
      MvPolynomial.pderiv 0 (C ((markedForm w).d j) * X j.succ)) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X_of_ne (Fin.succ_ne_zero j), mul_zero]
  rw [hsum, add_zero, mul_one, markedForm_c]

/-- 对第 `j` 次加一的形式导数读数。 -/
theorem markedPoly_pderiv_u (w : List ℕ) (j : Fin w.length) :
    MvPolynomial.pderiv j.succ (markedPoly w) =
      C ((3 : ℚ) ^ (w.length - 1 - (j : ℕ)) /
        (2 : ℚ) ^ (w.sum - prefixSum w (j : ℕ))) := by
  have hX0 : MvPolynomial.pderiv j.succ
      (C (markedForm w).c * X (0 : Fin (w.length + 1))) = 0 := by
    rw [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X_of_ne (Fin.succ_ne_zero j).symm,
      mul_zero]
  unfold markedPoly
  rw [map_add (MvPolynomial.pderiv j.succ), hX0, zero_add,
    map_sum (MvPolynomial.pderiv j.succ)]
  rw [Finset.sum_eq_single j]
  · rw [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X_self, mul_one, markedForm_d]
  · intro i _ hij
    have hne : (i.succ : Fin (w.length + 1)) ≠ j.succ :=
      fun h => hij (Fin.succ_injective _ h)
    rw [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X_of_ne hne, mul_zero]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- 两种读数之外的第三种说法：所有加一读数的总和恢复 `B`。

`weight w = 2^{S_r} · Σ_j (∂X_r/∂U_j)`，这正是下降判据里的常数项。 -/
theorem weight_eq_sum_readings (w : List ℕ) :
    (weight w : ℚ) =
      (2 : ℚ) ^ w.sum * ∑ j : Fin w.length,
        (3 : ℚ) ^ (w.length - 1 - (j : ℕ)) /
          (2 : ℚ) ^ (w.sum - prefixSum w (j : ℕ)) := by
  rw [weight_eq_sum]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hle : prefixSum w (j : ℕ) ≤ w.sum := prefixSum_le_sum w (j : ℕ)
  have hpow : (2 : ℚ) ^ w.sum = (2 : ℚ) ^ (w.sum - prefixSum w (j : ℕ)) *
      (2 : ℚ) ^ prefixSum w (j : ℕ) := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hpow]
  field_simp

end FormalDerivativeCollatz
