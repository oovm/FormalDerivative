import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Intervals
import FormalDerivativeSchanuel.SixExponentials.DetFactorization
import FormalDerivativeSchanuel.SixExponentials.NewtonExpansion

/-!
# 六指数定理：指数值行列式的定量上界

第十九个逻辑块：把第 3.3 步的上界组装起来。

* 实矩阵行列式展开上界（按列给界）；
* Newton 基矩阵行列式的 Vandermonde 上界；
* 差商矩阵行列式的阶乘型上界；
* 指数值行列式 `det(exp(A_m u_n))` 的总上界。
-/

open Polynomial Matrix

namespace FormalDerivativeSchanuel
namespace SixExponentials

/-- 实排列符号的绝对值为 1。 -/
theorem abs_perm_sign_real {n : Type*} [Fintype n] [DecidableEq n]
    (σ : Equiv.Perm n) : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- 实矩阵行列式的列式上界。 -/
theorem abs_det_le_col {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (B : n → ℝ) (h : ∀ i j, |M i j| ≤ B j) :
    |M.det| ≤ Nat.factorial (Fintype.card n) * ∏ j, B j := by
  classical
  rw [Matrix.det_apply']
  calc
    |∑ σ : Equiv.Perm n, (Equiv.Perm.sign σ : ℝ) * ∏ i, M (σ i) i|
        ≤ ∑ σ : Equiv.Perm n,
            |(Equiv.Perm.sign σ : ℝ) * ∏ i, M (σ i) i| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ σ : Equiv.Perm n, ∏ i, |M (σ i) i| := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [abs_mul, abs_perm_sign_real, one_mul, Finset.abs_prod]
    _ ≤ ∑ _σ : Equiv.Perm n, ∏ i, B i := by
          refine Finset.sum_le_sum fun σ _ => ?_
          exact Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => h (σ i) i)
    _ = Nat.factorial (Fintype.card n) * ∏ j, B j := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

/-- 实矩阵行列式的统一下界 `N! B^N`。 -/
theorem abs_det_le_uniform {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) {B : ℝ} (h : ∀ i j, |M i j| ≤ B) :
    |M.det| ≤ Nat.factorial (Fintype.card n) * B ^ Fintype.card n := by
  classical
  rw [Matrix.det_apply']
  calc
    |∑ σ : Equiv.Perm n, (Equiv.Perm.sign σ : ℝ) * ∏ i, M (σ i) i|
        ≤ ∑ σ : Equiv.Perm n,
            |(Equiv.Perm.sign σ : ℝ) * ∏ i, M (σ i) i| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ σ : Equiv.Perm n, ∏ i, |M (σ i) i| := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [abs_mul, abs_perm_sign_real, one_mul, Finset.abs_prod]
    _ ≤ ∑ _σ : Equiv.Perm n, B ^ Fintype.card n := by
          refine Finset.sum_le_sum fun σ _ => ?_
          calc
            (∏ i, |M (σ i) i|) ≤ ∏ _i : n, B := by
              refine Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) ?_
              intro i _
              exact h (σ i) i
            _ = B ^ Fintype.card n := by simp
    _ = Nat.factorial (Fintype.card n) * B ^ Fintype.card n := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

/-- `∑_{n<N} n = N(N-1)/2`。 -/
theorem sum_fin_val (N : ℕ) : (∑ n : Fin N, (n : ℕ)) = N * (N - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => i)]
  exact Finset.sum_range_id N

/-- 下三角 Vandermonde 乘积的绝对值上界。 -/
theorem abs_prod_Fin_lt_le {N : ℕ} (u : ℕ → ℝ) {T : ℝ}
    (hT : ∀ i : Fin N, |u i| ≤ T) :
    |∏ n : Fin N, ∏ j : Fin n.val, (u n - u j)| ≤
      (2 * T) ^ (N * (N - 1) / 2) := by
  classical
  simp only [Finset.abs_prod]
  have hfactor : ∀ n : Fin N, ∀ j : Fin n.val, |u n - u j| ≤ 2 * T := by
    intro n j
    have h1 : |u n| ≤ T := hT n
    have h2 : |u j| ≤ T := hT ⟨j.val, lt_trans j.isLt n.isLt⟩
    calc
      |u n - u j| ≤ |u n| + |u j| := abs_sub _ _
      _ ≤ T + T := add_le_add h1 h2
      _ = 2 * T := by ring
  have hprod_le : (∏ n : Fin N, ∏ j : Fin n.val, |u n - u j|) ≤
      ∏ n : Fin N, ∏ _j : Fin n.val, (2 * T) := by
    refine Finset.prod_le_prod₀ (fun n _ => ?_) (fun n _ => ?_)
    · exact Finset.prod_nonneg (fun j _ => abs_nonneg _)
    · exact Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) (fun j _ => hfactor n j)
  have hconst : (∏ n : Fin N, ∏ _j : Fin n.val, (2 * T)) =
      (2 * T) ^ (N * (N - 1) / 2) := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Finset.prod_pow_eq_pow_sum, sum_fin_val]
  exact hprod_le.trans_eq hconst

/-- Newton 基矩阵行列式的上界。 -/
theorem abs_det_newtonMat_le {N : ℕ} (u : ℕ → ℝ) {T : ℝ}
    (hT : ∀ i : Fin N, |u i| ≤ T) :
    |(newtonMat N u).det| ≤ (2 * T) ^ (N * (N - 1) / 2) := by
  rw [det_newtonMat]
  exact abs_prod_Fin_lt_le u hT

/-- 差商矩阵行列式的上界。 -/
theorem abs_det_ddMat_le {N : ℕ} (A : Fin N → ℝ) (u : ℕ → ℝ)
    (hu : StrictMono u) {L T : ℝ} (hL : ∀ m, |A m| ≤ L)
    (hT : ∀ j, j ≤ N - 1 → |u j| ≤ T) :
    |(ddMat N A u).det| ≤
      Nat.factorial N *
        ∏ k : Fin N,
          (L ^ k.val * Real.exp (L * T) / (Nat.factorial k.val : ℝ)) := by
  have h := abs_det_le_col (M := ddMat N A u)
    (B := fun k : Fin N =>
      L ^ k.val * Real.exp (L * T) / (Nat.factorial k.val : ℝ))
    (fun m k => abs_newtonCoeff_exp_le u hu (hL m) (fun j hj => hT j (by omega)))
  simpa only [Fintype.card_fin] using h

/-- 指数值行列式的总上界。 -/
theorem abs_det_expValMat_le {N : ℕ} (hN : 0 < N) (A : Fin N → ℝ) (u : ℕ → ℝ)
    (hu : StrictMono u) {L T : ℝ} (hL : ∀ m, |A m| ≤ L)
    (hT : ∀ j, j ≤ N - 1 → |u j| ≤ T) (hTN : ∀ n : Fin N, |u n| ≤ T) :
    |(expValMat N A u).det| ≤
      Nat.factorial N *
        (∏ k : Fin N,
          (L ^ k.val * Real.exp (L * T) / (Nat.factorial k.val : ℝ))) *
        (2 * T) ^ (N * (N - 1) / 2) := by
  have hL0 : 0 ≤ L := (abs_nonneg (A ⟨0, hN⟩)).trans (hL ⟨0, hN⟩)
  have hT0 : 0 ≤ T := (abs_nonneg (u 0)).trans (hTN ⟨0, hN⟩)
  have hA : 0 ≤ Nat.factorial N *
      ∏ k : Fin N,
        (L ^ k.val * Real.exp (L * T) / (Nat.factorial k.val : ℝ)) := by
    refine mul_nonneg (by positivity) (Finset.prod_nonneg fun k _ => ?_)
    exact div_nonneg (mul_nonneg (pow_nonneg hL0 _) (Real.exp_pos _).le) (by positivity)
  rw [det_expValMat hN A u hu, abs_mul]
  refine mul_le_mul (abs_det_ddMat_le A u hu hL hT) ?_ (abs_nonneg _) hA
  rw [det_newtonMat]
  exact abs_prod_Fin_lt_le u hTN

end SixExponentials
end FormalDerivativeSchanuel
