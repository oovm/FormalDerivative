import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.Perm.Sign

/-!
# 六指数定理：行列式的共轭上界

第九个逻辑块：若 \(N\times N\) 复矩阵的所有元素绝对值不超过 \(B\)，则

\[
|\det M|\le N!\,B^N.
\]

这是把矩阵元共轭上界传进行列式、再接入 `norm_conj_bound` 的桥梁。
-/

namespace FormalDerivativeSchanuel
namespace SixExponentials

open Matrix

/-- 排列符号作为复数时绝对值为 1。 -/
theorem norm_perm_sign {n : Type*} [Fintype n] [DecidableEq n]
    (σ : Equiv.Perm n) : ‖(Equiv.Perm.sign σ : ℂ)‖ = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- 行列式的元素上界。 -/
theorem norm_det_le {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) {B : ℝ} (h : ∀ i j, ‖M i j‖ ≤ B) :
    ‖M.det‖ ≤ Nat.factorial (Fintype.card n) * B ^ Fintype.card n := by
  classical
  rw [Matrix.det_apply']
  calc
    ‖∑ σ : Equiv.Perm n, (Equiv.Perm.sign σ : ℂ) * ∏ i, M (σ i) i‖
        ≤ ∑ σ : Equiv.Perm n,
            ‖(Equiv.Perm.sign σ : ℂ) * ∏ i, M (σ i) i‖ :=
          norm_sum_le _ _
    _ = ∑ σ : Equiv.Perm n, ∏ i, ‖M (σ i) i‖ := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [norm_mul, norm_perm_sign, one_mul, norm_prod]
    _ ≤ ∑ _σ : Equiv.Perm n, (B ^ Fintype.card n : ℝ) := by
          refine Finset.sum_le_sum fun σ _ => ?_
          calc
            (∏ i, ‖M (σ i) i‖) ≤ ∏ _i : n, B := by
              refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) ?_
              intro i _
              exact h (σ i) i
            _ = B ^ Fintype.card n := by simp
    _ = Nat.factorial (Fintype.card n) * B ^ Fintype.card n := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

end SixExponentials
end FormalDerivativeSchanuel
