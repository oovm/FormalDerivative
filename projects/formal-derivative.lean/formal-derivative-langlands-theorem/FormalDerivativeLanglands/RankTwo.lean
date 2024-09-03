/-
# 秩二局部识别：形式对数导数的可辨识边界

设计文档 13 的 Lean 版本：对 2×2 矩阵 `A`，
读数 `p_m = tr(A^m)` 满足 Newton 递推，前两次读数给出迹与行列式；
单位阵与 `I + N`（`N² = 0`）给出相同的全部读数，说明导数看不到幂零部分。
-/

import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.Basic

namespace FormalDerivativeLanglands

namespace RankTwo

open Matrix

variable {R : Type*} [CommRing R]

/-- 2×2 的 Cayley–Hamilton 恒等式：`A² = tr(A) A - det(A) · 1`。 -/
theorem cayley_hamilton_two (A : Matrix (Fin 2) (Fin 2) R) :
    A * A = A.trace • A - A.det • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.trace_fin_two, Matrix.det_fin_two, Fin.sum_univ_two,
      Matrix.smul_apply] <;>
    ring

/-- 前两次读数恢复行列式：`2 det A = (tr A)² - tr(A²)`。 -/
theorem two_mul_det_eq (A : Matrix (Fin 2) (Fin 2) R) :
    2 * A.det = A.trace ^ 2 - (A * A).trace := by
  simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Newton 递推（矩阵形式）：`A^(m+2) = tr(A) A^(m+1) - det(A) A^m`。 -/
theorem pow_recurrence (A : Matrix (Fin 2) (Fin 2) R) (m : ℕ) :
    A ^ (m + 2) = A.trace • A ^ (m + 1) - A.det • A ^ m := by
  have h : A ^ (m + 2) = A ^ m * (A * A) := by
    rw [show m + 2 = m + 1 + 1 by omega, pow_succ, pow_succ, mul_assoc]
  rw [h, cayley_hamilton_two, mul_sub, mul_smul_comm, mul_smul_comm, mul_one, ← pow_succ]

/-- Newton 递推（读数形式）：`p_{m+2} = tr(A) p_{m+1} - det(A) p_m`。 -/
theorem trace_pow_recurrence (A : Matrix (Fin 2) (Fin 2) R) (m : ℕ) :
    (A ^ (m + 2)).trace = A.trace * (A ^ (m + 1)).trace - A.det * (A ^ m).trace := by
  rw [pow_recurrence, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul]
  simp [smul_eq_mul]

/-! ## 失效见证：单位阵与幺幂 Jordan 块 -/

/-- 幂零矩阵 `N = [[0,1],[0,0]]`。 -/
def nilpotent : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0

/-- 幺幂矩阵 `1 + N`。 -/
def unipotent : Matrix (Fin 2) (Fin 2) ℚ := 1 + nilpotent

theorem nilpotent_sq : nilpotent * nilpotent = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [nilpotent, Matrix.mul_apply, Fin.sum_univ_two]

theorem unipotent_pow (m : ℕ) : unipotent ^ m = 1 + (m : ℚ) • nilpotent := by
  induction m with
  | zero => simp [unipotent]
  | succ m ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [unipotent, nilpotent, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply,
        Matrix.one_apply, smul_eq_mul] <;>
      (push_cast; ring_nf)

/-- 单位阵的全部读数：`p_m = 2`。 -/
theorem one_trace_pow (m : ℕ) :
    ((1 : Matrix (Fin 2) (Fin 2) ℚ) ^ m).trace = 2 := by
  rw [one_pow, Matrix.trace_fin_two]
  norm_num

/-- `1 + N` 的全部读数同样为 `2`。 -/
theorem unipotent_trace_pow (m : ℕ) : (unipotent ^ m).trace = 2 := by
  rw [unipotent_pow, Matrix.trace_fin_two]
  simp [Matrix.add_apply, nilpotent, smul_eq_mul]
  norm_num

/-- 读数相同但矩阵不同：`1 + N ≠ 1`。 -/
theorem unipotent_ne_one : unipotent ≠ 1 := by
  intro h
  have h01 : unipotent 0 1 = (1 : Matrix (Fin 2) (Fin 2) ℚ) 0 1 := by rw [h]
  simp [unipotent, nilpotent] at h01

/-! ## 第二读数区分行列式：`diag(2,0)` 与 `diag(1,1)` -/

def diag20 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.diagonal ![2, 0]

def diag11 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.diagonal ![1, 1]

theorem diag20_trace : diag20.trace = 2 := by
  rw [diag20, Matrix.trace_diagonal, Fin.sum_univ_two]
  norm_num

theorem diag11_trace : diag11.trace = 2 := by
  rw [diag11, Matrix.trace_diagonal, Fin.sum_univ_two]
  norm_num

theorem diag20_trace_sq : (diag20 * diag20).trace = 4 := by
  rw [diag20, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_two]
  norm_num [Pi.mul_apply, Fin.cons_zero, Fin.cons_succ]

theorem diag11_trace_sq : (diag11 * diag11).trace = 2 := by
  rw [diag11, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_two]
  norm_num [Pi.mul_apply, Fin.cons_zero, Fin.cons_succ]

theorem diag20_det : diag20.det = 0 := by
  rw [diag20, Matrix.det_diagonal, Fin.prod_univ_two]
  norm_num [Fin.cons_zero, Fin.cons_succ]

theorem diag11_det : diag11.det = 1 := by
  rw [diag11, Matrix.det_diagonal, Fin.prod_univ_two]
  norm_num [Fin.cons_zero, Fin.cons_succ]

/-- 第一读数相同，第二读数与行列式不同。 -/
theorem second_reading_separates :
    diag20.trace = diag11.trace ∧ (diag20 * diag20).trace ≠ (diag11 * diag11).trace ∧
      diag20.det ≠ diag11.det := by
  rw [diag20_trace, diag11_trace, diag20_trace_sq, diag11_trace_sq, diag20_det, diag11_det]
  norm_num

/-! ## 特征 2：第一、第二读数不足以定行列式

抽象形式：在特征 2 的交换环中，取满足 `ω² + ω + 1 = 0` 的元素 `ω`，
则 `diag(1,0)` 与 `diag(ω,ω+1)` 的 `p₁`、`p₂` 相同（都为 `1`），
但行列式分别为 `0` 与 `1`。 -/

/-- 特征 2 时 `-1 = 1`。 -/
theorem neg_one_eq_one_of_char_two {K : Type*} [CommRing K] [CharP K 2] : (-1 : K) = 1 := by
  have h1 : (1 : K) + 1 = 0 := by
    have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
    rw [show (2 : K) = 1 + 1 from by ring] at h2
    exact h2
  calc (-1 : K) = -1 + (1 + 1) := by rw [h1]; ring
    _ = 1 := by ring

/-- 特征 2 的读数见证。 -/
theorem char_two_readings {K : Type*} [CommRing K] [CharP K 2] (w : K)
    (hw : w ^ 2 + w + 1 = 0) :
    w + (w + 1) = 1 ∧ w ^ 2 + (w + 1) ^ 2 = 1 ∧ w * (w + 1) = 1 := by
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hneg : (-1 : K) = 1 := neg_one_eq_one_of_char_two
  constructor
  · calc w + (w + 1) = 2 * w + 1 := by ring
      _ = 1 := by rw [h2, zero_mul, zero_add]
  constructor
  · have hsq : w ^ 2 + w ^ 2 = 0 := by
      calc w ^ 2 + w ^ 2 = 2 * w ^ 2 := by ring
        _ = 0 := by rw [h2, zero_mul]
    calc w ^ 2 + (w + 1) ^ 2 = (w ^ 2 + w ^ 2) + (2 * w + 1) := by ring
      _ = (2 * w + 1) := by rw [hsq, zero_add]
      _ = 1 := by rw [h2, zero_mul, zero_add]
  · calc w * (w + 1) = w ^ 2 + w := by ring
      _ = -1 := by
        calc w ^ 2 + w = w ^ 2 + w + 1 - 1 := by ring
          _ = -1 := by rw [hw]; ring
      _ = 1 := hneg

end RankTwo

end FormalDerivativeLanglands
