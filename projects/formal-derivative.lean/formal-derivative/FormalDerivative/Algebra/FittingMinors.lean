import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Ideal.Maps

/-!
# Fitting 理想（0 阶）：极大子式零化余核

设 `R` 为交换环，`ι κ` 为有限类型，`A : Matrix ι κ R`（行 = 关系、列 = 生成元），
并令 `M := (ι → R) ⧸ LinearMap.range (A.mulVecLin)`。

本文件证明 0 阶 Fitting 理想的第一半：对任意单射 `e : ι ↪ κ`，方阵
`A.submatrix id e` 的行列式零化 `M`；从而由这些极大子式生成的理想
`fittingIdealZero A` 包含于 `M` 的零化子。

主证明路线：记 `A' = A.submatrix id e`。由 `A'.mul_adjugate` 得
`A'.det • x = A'.adjugate *ᵥ (A' *ᵥ x)`。另一方面 `A' *ᵥ y = ∑ i, y i • A.col (e i)`，
故对每个 `j`，`A'.det • Pi.single j 1 = ∑ i, (A'.adjugate.col j) i • A.col (e i)`，
落在 `Submodule.span R (Set.range A.col) = LinearMap.range A.mulVecLin` 中；于是
`A'.det • x` 也在其中。
-/

open scoped Matrix

namespace FormalDerivative

variable {R : Type*} [CommRing R] {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- 辅助：方阵 `A.submatrix id e` 的行列式乘以 `x` 落在 `A.mulVecLin` 的像中。 -/
private lemma det_submatrix_det_smul_mem_range
    [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι κ R) (e : ι ↪ κ) (x : ι → R) :
    (A.submatrix id e).det • x ∈ LinearMap.range (Matrix.mulVecLin A) := by
  rw [Matrix.range_mulVecLin]
  -- `A.submatrix id e` 乘向量即为按 `e` 取列的线性组合。
  have hmv : ∀ y : ι → R,
      (A.submatrix id e) *ᵥ y = ∑ i, y i • A.col (e i) := by
    intro y
    ext r
    rw [Matrix.mulVec_apply_eq_sum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply,
      Matrix.submatrix_apply, id_eq]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  -- 由 `A' * adjugate A' = det A' • 1` 得到单列恒等式。
  have hkey : ∀ j : ι,
      (A.submatrix id e) *ᵥ (A.submatrix id e).adjugate.col j
        = (A.submatrix id e).det • (Pi.single j (1 : R) : ι → R) := by
    intro j
    rw [← Matrix.mulVec_single_one (A.submatrix id e).adjugate j, Matrix.mulVec_mulVec,
      Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  -- 将 `det • x` 写成按基向量展开的形式。
  have hdet : (A.submatrix id e).det • x
      = ∑ j, x j • ((A.submatrix id e).det • (Pi.single j (1 : R) : ι → R)) := by
    have hx : x = ∑ j, x j • (Pi.single j (1 : R) : ι → R) := pi_eq_sum_univ' x
    conv_lhs => rw [hx]
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
  rw [hdet]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  rw [← hkey j, hmv]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨e i, rfl⟩)

/-- 对任意单射 `e : ι ↪ κ`，子方阵 `A.submatrix id e` 的行列式零化 `x` 所在的商模。 -/
theorem det_submatrix_smul_quotient_eq_zero
    [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι κ R) (e : ι ↪ κ) (x : ι → R) :
    (A.submatrix id e).det • (Submodule.Quotient.mk x :
      (ι → R) ⧸ LinearMap.range (Matrix.mulVecLin A)) = 0 := by
  rw [← Submodule.Quotient.mk_smul]
  rw [Submodule.Quotient.mk_eq_zero]
  exact det_submatrix_det_smul_mem_range A e x

/-- 0 阶 Fitting 理想：由表示矩阵 `A` 的所有极大子式（`ι ≅ κ` 的行列式）生成。 -/
noncomputable def fittingIdealZero
    [DecidableEq ι] (A : Matrix ι κ R) : Ideal R :=
  Ideal.span (Set.range fun e : ι ↪ κ => (A.submatrix id e).det)

/-- 0 阶 Fitting 理想包含于余核的零化子。 -/
theorem fittingIdealZero_le_annihilator
    [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι κ R) :
    fittingIdealZero A ≤ Module.annihilator R
      ((ι → R) ⧸ LinearMap.range (Matrix.mulVecLin A)) := by
  rw [fittingIdealZero, Ideal.span_le]
  rintro _ ⟨e, rfl⟩
  show (A.submatrix id e).det ∈ Module.annihilator R
    ((ι → R) ⧸ LinearMap.range (Matrix.mulVecLin A))
  rw [Module.mem_annihilator]
  intro y
  rw [← Submodule.Quotient.mk_out y]
  exact det_submatrix_smul_quotient_eq_zero A e (Quotient.out y)

/-- 若 `M` 与 `A` 的余核同构，则 `fittingIdealZero A` 零化 `M`。 -/
theorem fittingIdealZero_le_annihilator_of_equiv
    {M : Type*} [AddCommGroup M] [Module R M]
    [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι κ R)
    (φ : M ≃ₗ[R] ((ι → R) ⧸ LinearMap.range (Matrix.mulVecLin A))) :
    fittingIdealZero A ≤ Module.annihilator R M := by
  rw [φ.annihilator_eq]
  exact fittingIdealZero_le_annihilator A

end FormalDerivative
