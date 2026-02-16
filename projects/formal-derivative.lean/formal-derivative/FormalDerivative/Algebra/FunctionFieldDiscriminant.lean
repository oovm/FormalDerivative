import FormalDerivative.Algebra.FunctionFieldTraceDualBasis
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# 整基迹矩阵的判别式控制余不同

设 `A = F[X]`、`k = F(X)`、`B = ringOfIntegers F K`，
`b : Basis ι A B` 是 `B` 的 `A`-基。记 `e_i = b i`。

本文件把「迹矩阵的行列式」（即整基判别式）与「余不同」联系起来：

1. 迹值整性：`Tr(e_i e_j) ∈ A`（`trace_basis_mul_mem_range`），并由此定义
   `traceCoeff i j : F[X]`。
2. 判别式 `discA = det (traceCoeff i j)`，满足
   `algebraMap discA = (traceMatrix).det`（`discA_spec`），从而非零（`discA_ne_zero`）。
3. 核心：`discA · 𝔇⁻¹ ⊆ B`，即对任意 `x ∈ 1ᵛ = 𝔇⁻¹`，存在 `y : B` 使
   `(y : K) = algebraMap discA * x`（`disc_mul_traceDual_le`，及其分式理想形式
   `disc_mul_codifferent_le`）。单基向量版本为 `disc_mul_dualBase_mem`。

关键代数事实是 `det • M⁻¹ = adjugate M`（`disc_smul_inv_eq_adjugate`），
它把 `discA · dualBase j` 变成整元素 `∑ i, adjugateCoeff i j • e_i`。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors Matrix
open Polynomial FunctionField

noncomputable section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 800000
set_option linter.unusedSectionVars false

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

section Discriminant

variable (ι : Type*) [Fintype ι] [DecidableEq ι]
  (b : Module.Basis ι F[X] (ringOfIntegers F K))

/-! ## 1. 迹值整性 -/

/-- 整基乘积的迹落在 `A = F[X]` 的像中：`Tr(e_i e_j) ∈ A`。 -/
theorem trace_basis_mul_mem_range (i j : ι) :
    ∃ a : F[X],
      algebraMap F[X] F⟮X⟯ a = Algebra.trace F⟮X⟯ K ((b i : K) * (b j : K)) := by
  classical
  have hb : IsIntegral F[X] (((b i * b j : ringOfIntegers F K) : K)) :=
    (IsIntegralClosure.isIntegral_iff (R := F[X]) (A := ringOfIntegers F K)).mpr
      ⟨b i * b j, rfl⟩
  have htrace : IsIntegral F[X]
      (Algebra.trace F⟮X⟯ K (((b i * b j : ringOfIntegers F K) : K))) :=
    Algebra.isIntegral_trace hb
  obtain ⟨a, ha⟩ :=
    (IsIntegrallyClosed.isIntegral_iff (R := F[X]) (K := F⟮X⟯)).mp htrace
  refine ⟨a, ?_⟩
  rw [ha]
  congr 1

/-- 迹矩阵系数的多项式提升：`algebraMap (traceCoeff i j) = Tr(e_i e_j)`。 -/
noncomputable def traceCoeff (i j : ι) : F[X] :=
  Classical.choose (trace_basis_mul_mem_range F K ι b i j)

theorem traceCoeff_spec (i j : ι) :
    algebraMap F[X] F⟮X⟯ (traceCoeff F K ι b i j) =
      Algebra.trace F⟮X⟯ K ((b i : K) * (b j : K)) :=
  Classical.choose_spec (trace_basis_mul_mem_range F K ι b i j)

/-! ## 2. 判别式 -/

/-- 迹矩阵在 `F[X]` 上的多项式提升矩阵。 -/
noncomputable def traceMatrixPoly : Matrix ι ι F[X] :=
  Matrix.of fun i j => traceCoeff F K ι b i j

theorem traceMatrixPoly_map :
    (algebraMap F[X] F⟮X⟯ : F[X] →+* F⟮X⟯).mapMatrix (traceMatrixPoly F K ι b) =
      traceMatrix F K ι b := by
  ext i j
  rw [RingHom.mapMatrix_apply]
  simpa [traceMatrixPoly, traceMatrix] using traceCoeff_spec F K ι b i j

/-- 整基判别式：`discA = det (Tr(e_i e_j)) ∈ F[X]`。 -/
noncomputable def discA : F[X] :=
  (traceMatrixPoly F K ι b).det

/-- 判别式的像等于迹矩阵的行列式。 -/
theorem discA_spec :
    algebraMap F[X] F⟮X⟯ (discA F K ι b) = (traceMatrix F K ι b).det := by
  have h := RingHom.map_det (algebraMap F[X] F⟮X⟯ : F[X] →+* F⟮X⟯)
    (traceMatrixPoly F K ι b)
  rw [traceMatrixPoly_map F K ι b] at h
  simpa [discA] using h

/-- 判别式非零。 -/
theorem discA_ne_zero : discA F K ι b ≠ 0 := by
  intro h
  have hdet := discA_spec F K ι b
  rw [h, map_zero] at hdet
  exact traceMatrix_det_ne_zero F K ι b hdet.symm

/-! ## 3. `det • M⁻¹ = adjugate M` -/

/-- `algebraMap discA • M⁻¹ = adjugate M`（`M = traceMatrix`）。 -/
theorem disc_smul_inv_eq_adjugate :
    algebraMap F[X] F⟮X⟯ (discA F K ι b) • (traceMatrix F K ι b)⁻¹ =
      Matrix.adjugate (traceMatrix F K ι b) := by
  rw [Matrix.inv_def, smul_smul]
  have hdet : (traceMatrix F K ι b).det ≠ 0 := traceMatrix_det_ne_zero F K ι b
  rw [discA_spec, Ring.inverse_eq_inv, mul_inv_cancel₀ hdet, one_smul]

/-! ## 4. 伴随矩阵系数的多项式提升 -/

/-- 伴随矩阵系数的多项式提升：`algebraMap (adjugateCoeff i j) = adjugate M i j`。 -/
noncomputable def adjugateCoeff (i j : ι) : F[X] :=
  Matrix.adjugate (traceMatrixPoly F K ι b) i j

theorem adjugateCoeff_spec (i j : ι) :
    algebraMap F[X] F⟮X⟯ (adjugateCoeff F K ι b i j) =
      Matrix.adjugate (traceMatrix F K ι b) i j := by
  have h := RingHom.map_adjugate (algebraMap F[X] F⟮X⟯ : F[X] →+* F⟮X⟯)
    (traceMatrixPoly F K ι b)
  rw [traceMatrixPoly_map F K ι b] at h
  have h' := congrFun (congrFun h i) j
  rw [RingHom.mapMatrix_apply] at h'
  simpa [adjugateCoeff] using h'

/-- 逐项恒等式：`algebraMap discA * (M⁻¹) i j = algebraMap (adjugateCoeff i j)`。 -/
theorem disc_mul_inv_apply (i j : ι) :
    algebraMap F[X] F⟮X⟯ (discA F K ι b) * (traceMatrix F K ι b)⁻¹ i j =
      algebraMap F[X] F⟮X⟯ (adjugateCoeff F K ι b i j) := by
  have h := congrFun (congrFun (disc_smul_inv_eq_adjugate F K ι b) i) j
  rw [Matrix.smul_apply, smul_eq_mul] at h
  rw [h, adjugateCoeff_spec]

/-! ## 5. `discA · dualBase j` 整 -/

/-- **核心（单基向量）**：`discA · dualBase j` 是整元素。 -/
theorem disc_mul_dualBase_mem (j : ι) :
    ∃ y : ringOfIntegers F K,
      (y : K) = algebraMap F[X] F⟮X⟯ (discA F K ι b) • dualBase F K ι b j := by
  classical
  refine ⟨∑ i, adjugateCoeff F K ι b i j • b i, ?_⟩
  rw [coe_sum_expansion, dualBase, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [smul_smul, disc_mul_inv_apply]

/-! ## 6. 余不同的扩张 -/

/-- 迹对偶成员与基向量的迹落在 `A` 的像中。 -/
theorem trace_mul_basis_mem_range {x : K}
    (hx : x ∈ Submodule.traceDual F[X] F⟮X⟯ (1 : Submodule (ringOfIntegers F K) K))
    (j : ι) :
    ∃ a : F[X], algebraMap F[X] F⟮X⟯ a = Algebra.trace F⟮X⟯ K (x * (b j : K)) := by
  have ha : (algebraMap (ringOfIntegers F K) K (b j)) ∈
      (1 : Submodule (ringOfIntegers F K) K) :=
    Submodule.mem_one.mpr ⟨b j, rfl⟩
  have h := ((Submodule.mem_traceDual (A := F[X]) (K := F⟮X⟯)).mp hx)
    (algebraMap (ringOfIntegers F K) K (b j)) ha
  rw [Algebra.traceForm_apply] at h
  exact RingHom.mem_range.mp h

/-- 迹对偶成员的迹展开系数。 -/
noncomputable def dualCoeff {x : K}
    (hx : x ∈ Submodule.traceDual F[X] F⟮X⟯ (1 : Submodule (ringOfIntegers F K) K))
    (j : ι) : F[X] :=
  Classical.choose (trace_mul_basis_mem_range F K ι b hx j)

theorem dualCoeff_spec {x : K}
    (hx : x ∈ Submodule.traceDual F[X] F⟮X⟯ (1 : Submodule (ringOfIntegers F K) K))
    (j : ι) :
    algebraMap F[X] F⟮X⟯ (dualCoeff F K ι b hx j) =
      Algebra.trace F⟮X⟯ K (x * (b j : K)) :=
  Classical.choose_spec (trace_mul_basis_mem_range F K ι b hx j)

/-- 迹对偶成员是 `dualBase` 的 `A`-线性组合。 -/
theorem traceDual_expansion {x : K}
    (hx : x ∈ Submodule.traceDual F[X] F⟮X⟯ (1 : Submodule (ringOfIntegers F K) K)) :
    x = ∑ j, algebraMap F[X] F⟮X⟯ (dualCoeff F K ι b hx j) • dualBase F K ι b j := by
  classical
  let c : ι → F[X] := fun j => dualCoeff F K ι b hx j
  change x = ∑ j, algebraMap F[X] F⟮X⟯ (c j) • dualBase F K ι b j
  have hpair : ∀ k, Algebra.trace F⟮X⟯ K
      ((x - ∑ j, algebraMap F[X] F⟮X⟯ (c j) • dualBase F K ι b j) * (b k : K)) = 0 := by
    intro k
    rw [sub_mul, map_sub, sub_eq_zero]
    have h1 : Algebra.trace F⟮X⟯ K (x * (b k : K)) = algebraMap F[X] F⟮X⟯ (c k) :=
      (dualCoeff_spec F K ι b hx k).symm
    have h2 : Algebra.trace F⟮X⟯ K
        ((∑ j, algebraMap F[X] F⟮X⟯ (c j) • dualBase F K ι b j) * (b k : K)) =
        algebraMap F[X] F⟮X⟯ (c k) := by
      rw [Finset.sum_mul, trace_sum_apply]
      have hterm : ∀ j, Algebra.trace F⟮X⟯ K
          ((algebraMap F[X] F⟮X⟯ (c j) • dualBase F K ι b j) * (b k : K))
            = algebraMap F[X] F⟮X⟯ (c j) • (if k = j then 1 else 0) := by
        intro j
        rw [Algebra.smul_mul_assoc, map_smul, dualBase_pairing]
      simp only [hterm]
      rw [Finset.sum_eq_single k
        (fun j _ hj => by rw [ite_eq_right (Ne.symm hj), smul_zero])
        (by intro hk; exact absurd (Finset.mem_univ k) hk)]
      simp
    rw [h1, h2]
  have hzero : x - ∑ j, algebraMap F[X] F⟮X⟯ (c j) • dualBase F K ι b j = 0 := by
    refine (traceForm_nondegenerate F⟮X⟯ K).1 _ (fun z => ?_)
    have hfun : (Algebra.traceForm F⟮X⟯ K)
        (x - ∑ j, algebraMap F[X] F⟮X⟯ (c j) • dualBase F K ι b j) = 0 := by
      apply LinearMap.ext_on_range (v := fun k => (b k : K)) (basisBase_span F K ι b)
      intro k
      rw [LinearMap.zero_apply, Algebra.traceForm_apply]
      exact hpair k
    have := DFunLike.congr_fun hfun z
    simpa using this
  exact sub_eq_zero.mp hzero

/-- 整元素组合的坐标展开（一般系数）。 -/
theorem coe_sum_smul (p : ι → F[X]) (y : ι → ringOfIntegers F K) :
    ((∑ j, p j • y j : ringOfIntegers F K) : K) =
      ∑ j, algebraMap F[X] F⟮X⟯ (p j) • (y j : K) := by
  change algebraMap (ringOfIntegers F K) K (∑ j, p j • y j) =
    ∑ j, algebraMap F[X] F⟮X⟯ (p j) • (y j : K)
  rw [map_sum (algebraMap (ringOfIntegers F K) K) (fun j => p j • y j) Finset.univ]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  show algebraMap (ringOfIntegers F K) K (p j • y j) =
    algebraMap F[X] F⟮X⟯ (p j) • (y j : K)
  rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply F[X] (ringOfIntegers F K) K,
    IsScalarTower.algebraMap_apply F[X] F⟮X⟯ K, ← Algebra.smul_def]
  rfl

/-- **核心（余不同）**：`discA` 把迹对偶 `1ᵛ = 𝔇⁻¹` 映入 `B`。 -/
theorem disc_mul_traceDual_le {x : K}
    (hx : x ∈ Submodule.traceDual F[X] F⟮X⟯ (1 : Submodule (ringOfIntegers F K) K)) :
    ∃ y : ringOfIntegers F K,
      (y : K) = algebraMap F[X] F⟮X⟯ (discA F K ι b) • x := by
  classical
  choose y hy using fun j => disc_mul_dualBase_mem F K ι b j
  refine ⟨∑ j, dualCoeff F K ι b hx j • y j, ?_⟩
  rw [coe_sum_smul]
  conv_rhs => rw [traceDual_expansion F K ι b hx]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [hy j, smul_comm]

/-- **核心（分式理想形式）**：`discA · 𝔇⁻¹ ⊆ B`。 -/
theorem disc_mul_codifferent_le (x : K)
    (hx : x ∈ ((differentIdeal F[X] (ringOfIntegers F K) :
      FractionalIdeal (ringOfIntegers F K)⁰ K))⁻¹) :
    ∃ y : ringOfIntegers F K,
      (y : K) = algebraMap F[X] F⟮X⟯ (discA F K ι b) • x := by
  rw [← dual_one_eq_differentIdeal_inv F K] at hx
  have hx' : x ∈ (FractionalIdeal.dual F[X] F⟮X⟯
      (1 : FractionalIdeal (ringOfIntegers F K)⁰ K) :
        Submodule (ringOfIntegers F K) K) :=
    FractionalIdeal.mem_coeToSubmodule.mp hx
  rw [FractionalIdeal.coeToSubmodule_dual_one F[X] F⟮X⟯ K (ringOfIntegers F K)] at hx'
  exact disc_mul_traceDual_le F K ι b hx'

end Discriminant

end

end FormalDerivative
