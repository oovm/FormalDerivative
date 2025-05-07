import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.Fin.Basic
import Mathlib.Basic.Real.Basic

/-!
# 六指数定理：Newton 基多项式

第十六个逻辑块：对实节点序列 `u : ℕ → ℝ`，定义 Newton 基多项式

`N_k(X) = ∏_{j<k} (X - u_j)`。

记录其首一性、次数、在节点上的取值等基本性质，供 Newton 插值展开使用。
-/

open Polynomial
open Finset

namespace FormalDerivativeSchanuel
namespace SixExponentials

/-- Newton 基多项式 `N_k(X) = ∏_{j<k} (X - u_j)`。 -/
noncomputable def newtonPoly (u : ℕ → ℝ) (k : ℕ) : ℝ[X] :=
  ∏ j : Fin k, (X - C (u j))

/-- Newton 基多项式是首一的。 -/
theorem newtonPoly_monic (u : ℕ → ℝ) (k : ℕ) : (newtonPoly u k).Monic := by
  rw [newtonPoly]
  exact monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

/-- Newton 基多项式的次数为 `k`。 -/
theorem newtonPoly_natDegree (u : ℕ → ℝ) (k : ℕ) :
    (newtonPoly u k).natDegree = k := by
  rw [newtonPoly, natDegree_prod_of_monic Finset.univ
    (fun j : Fin k => X - C (u j)) (fun _ _ => monic_X_sub_C _)]
  simp

/-- Newton 基多项式最高次系数为 `1`。 -/
theorem newtonPoly_coeff_self (u : ℕ → ℝ) (k : ℕ) :
    (newtonPoly u k).coeff k = 1 := by
  have h := (newtonPoly_monic u k).coeff_natDegree
  rwa [newtonPoly_natDegree u k] at h

/-- 在更早的节点 `u_j`（`j < k`）处取零。 -/
theorem newtonPoly_eval_of_lt {u : ℕ → ℝ} {j k : ℕ} (hj : j < k) :
    (newtonPoly u k).eval (u j) = 0 := by
  rw [newtonPoly, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ ⟨j, hj⟩) (by simp)

/-- 在自身节点 `u_k` 处的取值。 -/
theorem newtonPoly_eval_self (u : ℕ → ℝ) (k : ℕ) :
    (newtonPoly u k).eval (u k) = ∏ j : Fin k, (u k - u j) := by
  rw [newtonPoly, eval_prod]
  simp

/-- 若节点严格递增，则 `N_k(u_k) ≠ 0`。 -/
theorem newtonPoly_eval_self_ne_zero {u : ℕ → ℝ} (hu : StrictMono u) (k : ℕ) :
    (newtonPoly u k).eval (u k) ≠ 0 := by
  rw [newtonPoly_eval_self]
  exact Finset.prod_ne_zero_iff.mpr fun j _ => by
    have hj : (j : ℕ) < k := j.isLt
    have hlt : u j < u k := hu hj
    linarith

end SixExponentials
end FormalDerivativeSchanuel
