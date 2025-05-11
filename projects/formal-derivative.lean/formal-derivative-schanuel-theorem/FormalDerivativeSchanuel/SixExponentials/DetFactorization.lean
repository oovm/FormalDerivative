import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import FormalDerivativeSchanuel.SixExponentials.NewtonExpansion

/-!
# 六指数定理：指数值行列式的 Newton 分解

第十八个逻辑块：对严格递增实节点序列 `u : ℕ → ℝ`、频率 `A : Fin N → ℝ`，定义

* `expValMat N A u`：元素为 `exp(A_m u_n)` 的指数值矩阵；
* `ddMat N A u`：差商系数矩阵；
* `newtonMat N u`：Newton 基取值矩阵 `(N_k(u_n))`。

证明矩阵分解

`expValMat N A u = ddMat N A u * (newtonMat N u)ᵀ`，

从而指数值行列式等于差商行列式乘 Newton 基行列式；
`newtonMat` 是下三角矩阵，其行列式为对角线乘积。
-/

open Polynomial Matrix

namespace FormalDerivativeSchanuel
namespace SixExponentials

/-- 指数值矩阵 `(exp(A_m u_n))`。 -/
noncomputable def expValMat (N : ℕ) (A : Fin N → ℝ) (u : ℕ → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  fun m n => Real.exp (A m * u n)

/-- 差商矩阵 `(c_k(exp(A_m ·)))`。 -/
noncomputable def ddMat (N : ℕ) (A : Fin N → ℝ) (u : ℕ → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  fun m k => newtonCoeff u (fun t => Real.exp (A m * t)) k.val

/-- Newton 基取值矩阵 `(N_k(u_n))`。 -/
noncomputable def newtonMat (N : ℕ) (u : ℕ → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun n k => (newtonPoly u k.val).eval (u n)

/-- 指数值矩阵分解为差商矩阵与 Newton 基矩阵转置之积。 -/
theorem expValMat_eq_mul_transpose {N : ℕ} (hN : 0 < N) (A : Fin N → ℝ)
    (u : ℕ → ℝ) (hu : StrictMono u) :
    expValMat N A u = ddMat N A u * (newtonMat N u)ᵀ := by
  ext m n
  rw [Matrix.mul_apply]
  simp only [expValMat, ddMat, newtonMat, Matrix.transpose_apply]
  have hn : (n : ℕ) ≤ N - 1 := by omega
  rw [← prefixInterp_eval u hu (fun t => Real.exp (A m * t)) hn]
  rw [prefixInterp_eq_sum_newton u hu]
  rw [Polynomial.eval_finsetSum]
  have hNr : N - 1 + 1 = N := Nat.sub_add_cancel hN
  rw [hNr, Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C]

/-- `newtonMat` 是下三角矩阵。 -/
theorem newtonMat_isLowerTriangular {N : ℕ} (u : ℕ → ℝ) :
    (newtonMat N u).IsLowerTriangular := by
  intro i j hij
  have hlt : i < j := by simpa using hij
  exact newtonPoly_eval_of_lt hlt

/-- `newtonMat` 的行列式为对角线乘积。 -/
theorem det_newtonMat {N : ℕ} (u : ℕ → ℝ) :
    (newtonMat N u).det = ∏ n : Fin N, ∏ j : Fin n.val, (u n - u j) := by
  rw [Matrix.det_of_isLowerTriangular _ (newtonMat_isLowerTriangular u)]
  simp [newtonMat, newtonPoly_eval_self]

/-- 指数值行列式的分解。 -/
theorem det_expValMat {N : ℕ} (hN : 0 < N) (A : Fin N → ℝ) (u : ℕ → ℝ)
    (hu : StrictMono u) :
    (expValMat N A u).det = (ddMat N A u).det * (newtonMat N u).det := by
  rw [expValMat_eq_mul_transpose hN A u hu, Matrix.det_mul, Matrix.det_transpose]

end SixExponentials
end FormalDerivativeSchanuel
