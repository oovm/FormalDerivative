import FormalDerivative.Algebra.WronskianChain
import FormalDerivative.Algebra.Differentiation

/-!
# 多项式图表的局部界：无穷远位置

Benedetto 形式的 Mason–Stothers 局部界在无穷远位置是

`ord_∞(W) ≥ max{ord_∞ a, ord_∞ b, ord_∞ c} + min{...} + 1`，

其中多出来的 `+1` 正是典范除子 `div(dX)` 在 `X = ∞` 处的贡献：`ord_∞(dX) = −2`。

对多项式 `A + B = C`，Wronskian `W = C·A' − A·C'` 满足三种配对给出的次数上界

`deg W < deg A + deg B`、`deg W < deg A + deg C`、`deg W < deg B + deg C`，

而 `deg C ≤ max (deg A) (deg B)`；于是

`deg W + 1 ≤ max{deg} + min{deg}`，

即 `ord_∞(W) + 1 ≥ −(max + min){ord_∞}`，与上式一致（`ord_∞ = −deg`）。

本文件证明这条纯多项式的不等式，供随后与有限位置重数界合并成完整局部界。
-/

namespace FormalDerivative

open Polynomial

variable {K : Type*} [Field K] [DecidableEq K]

/-- 三数最值配平的整数形式。

若 `w ≤ min x y + z` 且 `z ≤ max x y`，则 `w ≤ max x (max y z) + min x (min y z)`。
证明按六种大小关系分情形，全部化为线性算术。 -/
theorem int_le_max_add_min_of_le_add {x y z w : ℤ} (h : w ≤ min x y + z)
    (hz : z ≤ max x y) : w ≤ max x (max y z) + min x (min y z) := by
  simp only [max_def, min_def] at h hz ⊢
  split_ifs at h hz ⊢ <;> linarith

/-- 自然数版本的三数最值配平。 -/
theorem nat_le_max_add_min_of_le_add {x y z w : ℕ} (h : w ≤ min x y + z)
    (hz : z ≤ max x y) : w ≤ max x (max y z) + min x (min y z) := by
  have h' : (w : ℤ) ≤ min (x : ℤ) (y : ℤ) + (z : ℤ) := by
    have : ((min x y + z : ℕ) : ℤ) = min (x : ℤ) (y : ℤ) + (z : ℤ) := by
      push_cast
      rfl
    rw [← this]
    exact_mod_cast h
  have hz' : (z : ℤ) ≤ max (x : ℤ) (y : ℤ) := by
    have : ((max x y : ℕ) : ℤ) = max (x : ℤ) (y : ℤ) := by push_cast; rfl
    rw [← this]
    exact_mod_cast hz
  have key := int_le_max_add_min_of_le_add h' hz'
  have hcast : max (x : ℤ) (max (y : ℤ) (z : ℤ)) + min (x : ℤ) (min (y : ℤ) (z : ℤ)) =
      ((max x (max y z) + min x (min y z) : ℕ) : ℤ) := by
    push_cast
    rfl
  rw [hcast] at key
  exact_mod_cast key

/-- **无穷远局部界的多项式形式**：`deg W + 1 ≤ max{deg} + min{deg}`。

`W = A'B − AB'` 是 `A + B = C` 的 Wronskian（三种配对给出同一个 `W` 的相反数），
`W ≠ 0`。取 `ord_∞ = −deg` 即得 `ord_∞(W) ≥ max + min + 1`。 -/
theorem polynomial_wronskian_natDegree_add_one_le {A B C : K[X]} (h : A + B = C)
    (hW : Polynomial.derivative A * B - A * Polynomial.derivative B ≠ 0) :
    (Polynomial.derivative A * B - A * Polynomial.derivative B).natDegree + 1 ≤
      max A.natDegree (max B.natDegree C.natDegree) +
        min A.natDegree (min B.natDegree C.natDegree) := by
  -- 三种配对的次数上界
  have hAB : (Polynomial.derivative A * B - A * Polynomial.derivative B).natDegree + 1 ≤
      A.natDegree + B.natDegree := by
    have hne : Polynomial.wronskian A B ≠ 0 := by
      rw [Polynomial.wronskian]
      rw [show A * Polynomial.derivative B - Polynomial.derivative A * B =
        -(Polynomial.derivative A * B - A * Polynomial.derivative B) by ring]
      exact neg_ne_zero.mpr hW
    have := polynomial_natDegree_wronskian_lt_add hne
    rw [Polynomial.wronskian] at this
    rw [show A * Polynomial.derivative B - Polynomial.derivative A * B =
      -(Polynomial.derivative A * B - A * Polynomial.derivative B) by ring] at this
    rw [Polynomial.natDegree_neg] at this
    omega
  have hAC : (Polynomial.derivative A * B - A * Polynomial.derivative B).natDegree + 1 ≤
      A.natDegree + C.natDegree := by
    have hne : Polynomial.wronskian A C ≠ 0 := by
      rw [Polynomial.wronskian]
      rw [show A * Polynomial.derivative C - Polynomial.derivative A * C =
        -(Polynomial.derivative A * B - A * Polynomial.derivative B) by
        rw [← h, Polynomial.derivative_add]; ring]
      exact neg_ne_zero.mpr hW
    have := polynomial_natDegree_wronskian_lt_add hne
    rw [Polynomial.wronskian] at this
    rw [show A * Polynomial.derivative C - Polynomial.derivative A * C =
      -(Polynomial.derivative A * B - A * Polynomial.derivative B) by
      rw [← h, Polynomial.derivative_add]; ring] at this
    rw [Polynomial.natDegree_neg] at this
    omega
  have hBC : (Polynomial.derivative A * B - A * Polynomial.derivative B).natDegree + 1 ≤
      B.natDegree + C.natDegree := by
    have hne : Polynomial.wronskian B C ≠ 0 := by
      rw [Polynomial.wronskian]
      rw [show B * Polynomial.derivative C - Polynomial.derivative B * C =
        (Polynomial.derivative A * B - A * Polynomial.derivative B) by
        rw [← h, Polynomial.derivative_add]; ring]
      exact hW
    have := polynomial_natDegree_wronskian_lt_add hne
    rw [Polynomial.wronskian] at this
    rw [show B * Polynomial.derivative C - Polynomial.derivative B * C =
      (Polynomial.derivative A * B - A * Polynomial.derivative B) by
      rw [← h, Polynomial.derivative_add]; ring] at this
    omega
  -- `w + 1 ≤ min (a+c) (b+c) = min a b + c`
  have hmin : (Polynomial.derivative A * B - A * Polynomial.derivative B).natDegree + 1 ≤
      min A.natDegree B.natDegree + C.natDegree := by
    have : min (A.natDegree + C.natDegree) (B.natDegree + C.natDegree) =
        min A.natDegree B.natDegree + C.natDegree := by omega
    omega
  have hCdeg : C.natDegree ≤ max A.natDegree B.natDegree := by
    rw [← h]
    exact Polynomial.natDegree_add_le A B
  exact nat_le_max_add_min_of_le_add (by omega) hCdeg

end FormalDerivative
