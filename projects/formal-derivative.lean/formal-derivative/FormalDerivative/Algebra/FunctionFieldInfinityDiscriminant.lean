import FormalDerivative.Algebra.FunctionFieldInfinityKaehlerAnnihilation
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# 倒数图：整基迹矩阵的判别式控制余不同

把 `FunctionFieldDiscriminant.lean`（有限图 `F[X]`）整体镜像到倒数图
`F[Y]`（`Y = X⁻¹`）：

* `A = ↥(infinityPolynomials F K)`（`≅ F[X]`），
* `k = ↥(infinityChartField F K)`（`= F(X)`），
* `B = InfinityIntegers F K`（`A` 在 `K` 中的整闭包）。

设 `b : Basis ι A B` 是 `B` 的 `A`-基，记 `e_i = b i`。本文件把「迹矩阵的行列式」
（即整基判别式）与「余不同」联系起来：

1. 迹值整性：`Tr(e_i e_j) ∈ A`（`infinityTrace_basis_mul_mem_range`），并由此定义
   `infinityTraceCoeff i j`。
2. 判别式 `infinityDiscA = det (infinityTraceCoeff i j)`，满足
   `algebraMap infinityDiscA = (infinityTraceMatrix).det`（`infinityDiscA_spec`），
   从而非零（`infinityDiscA_ne_zero`）。
3. 核心：`infinityDiscA · (𝔇_∞)⁻¹ ⊆ O_{K,∞}`，即对任意 `x ∈ (𝔇_∞)⁻¹`，存在
   `y : O_{K,∞}` 使 `(y : K) = algebraMap infinityDiscA • x`
   （`infinityDisc_mul_traceDual_le`，及其分式理想形式 `infinityDisc_mul_codifferent_le`）。
   单基向量版本为 `infinityDisc_mul_dualBase_mem`。
4. 关键代数事实是 `det • M⁻¹ = adjugate M`（`infinityDisc_smul_inv_eq_adjugate`），
   它把 `infinityDiscA · infinityDualBase j` 变成整元素
   `∑ i, infinityAdjugateCoeff i j • e_i`。

## 与有限图版本的差异

倒数图的隐性代数实例与 `infinityChart_tower` 只在默认透明度下 defeq，
`Submodule.traceDual` / `FractionalIdeal.dual` 的实例参数全部用 `@` 显式钉住
（传 `infinityChart_tower F K`），并开启 `backward.isDefEq.respectTransparency false`。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors Matrix IntermediateField.algebraAdjoinAdjoin
open Polynomial FunctionField

noncomputable section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 800000
set_option linter.unusedSectionVars false
-- 倒数图的隐性代数实例与 `infinityChart_tower` 只在默认透明度下 defeq。
set_option backward.isDefEq.respectTransparency false

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

section InfinityDiscriminant

variable (ι : Type*) [Fintype ι] [DecidableEq ι]
  (b : Module.Basis ι ↥(infinityPolynomials F K) (InfinityIntegers F K))

/-! ## 1. 迹值整性 -/

/-- 整基乘积的迹落在 `A = F[Y]` 的像中：`Tr(e_i e_j) ∈ A`。 -/
theorem infinityTrace_basis_mul_mem_range (i j : ι) :
    ∃ a : ↥(infinityPolynomials F K),
      algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K) a =
        Algebra.trace ↥(infinityChartField F K) K ((b i : K) * (b j : K)) := by
  classical
  have hb : IsIntegral ↥(infinityPolynomials F K)
      (((b i * b j : InfinityIntegers F K) : K)) :=
    (IsIntegralClosure.isIntegral_iff (R := ↥(infinityPolynomials F K))
      (A := InfinityIntegers F K)).mpr ⟨b i * b j, rfl⟩
  have htrace : IsIntegral ↥(infinityPolynomials F K)
      (Algebra.trace ↥(infinityChartField F K) K
        (((b i * b j : InfinityIntegers F K) : K))) :=
    Algebra.isIntegral_trace hb
  obtain ⟨a, ha⟩ :=
    (IsIntegrallyClosed.isIntegral_iff (R := ↥(infinityPolynomials F K))
      (K := ↥(infinityChartField F K))).mp htrace
  refine ⟨a, ?_⟩
  rw [ha]
  congr 1

/-- 迹矩阵系数的多项式提升：`algebraMap (infinityTraceCoeff i j) = Tr(e_i e_j)`。 -/
noncomputable def infinityTraceCoeff (i j : ι) : ↥(infinityPolynomials F K) :=
  Classical.choose (infinityTrace_basis_mul_mem_range F K ι b i j)

theorem infinityTraceCoeff_spec (i j : ι) :
    algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K)
        (infinityTraceCoeff F K ι b i j) =
      Algebra.trace ↥(infinityChartField F K) K ((b i : K) * (b j : K)) :=
  Classical.choose_spec (infinityTrace_basis_mul_mem_range F K ι b i j)

/-! ## 2. 判别式 -/

/-- 迹矩阵在 `F[Y]` 上的多项式提升矩阵。 -/
noncomputable def infinityTraceMatrixPoly : Matrix ι ι ↥(infinityPolynomials F K) :=
  Matrix.of fun i j => infinityTraceCoeff F K ι b i j

theorem infinityTraceMatrixPoly_map :
    (algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K) :
        ↥(infinityPolynomials F K) →+* ↥(infinityChartField F K)).mapMatrix
        (infinityTraceMatrixPoly F K ι b) =
      infinityTraceMatrix F K ι b := by
  ext i j
  exact congrArg Subtype.val (infinityTraceCoeff_spec F K ι b i j)

/-- 整基判别式：`infinityDiscA = det (Tr(e_i e_j)) ∈ F[Y]`。 -/
noncomputable def infinityDiscA : ↥(infinityPolynomials F K) :=
  (infinityTraceMatrixPoly F K ι b).det

/-- 判别式的像等于迹矩阵的行列式。 -/
theorem infinityDiscA_spec :
    algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K)
        (infinityDiscA F K ι b) =
      (infinityTraceMatrix F K ι b).det := by
  have h := RingHom.map_det
    (algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K) :
      ↥(infinityPolynomials F K) →+* ↥(infinityChartField F K))
    (infinityTraceMatrixPoly F K ι b)
  rw [infinityTraceMatrixPoly_map F K ι b] at h
  simpa [infinityDiscA] using h

/-- 判别式非零。 -/
theorem infinityDiscA_ne_zero : infinityDiscA F K ι b ≠ 0 := by
  intro h
  have hdet := infinityDiscA_spec F K ι b
  rw [h, map_zero] at hdet
  exact infinityTraceMatrix_det_ne_zero F K ι b hdet.symm

/-! ## 3. `det • M⁻¹ = adjugate M` -/

/-- `algebraMap infinityDiscA • M⁻¹ = adjugate M`（`M = infinityTraceMatrix`）。 -/
theorem infinityDisc_smul_inv_eq_adjugate :
    algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K)
        (infinityDiscA F K ι b) • (infinityTraceMatrix F K ι b)⁻¹ =
      Matrix.adjugate (infinityTraceMatrix F K ι b) := by
  rw [Matrix.inv_def, smul_smul]
  have hdet : (infinityTraceMatrix F K ι b).det ≠ 0 :=
    infinityTraceMatrix_det_ne_zero F K ι b
  rw [infinityDiscA_spec, Ring.inverse_eq_inv, mul_inv_cancel₀ hdet, one_smul]

/-! ## 4. 伴随矩阵系数的多项式提升 -/

/-- 伴随矩阵系数的多项式提升：`algebraMap (infinityAdjugateCoeff i j) = adjugate M i j`。 -/
noncomputable def infinityAdjugateCoeff (i j : ι) : ↥(infinityPolynomials F K) :=
  Matrix.adjugate (infinityTraceMatrixPoly F K ι b) i j

theorem infinityAdjugateCoeff_spec (i j : ι) :
    algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K)
        (infinityAdjugateCoeff F K ι b i j) =
      Matrix.adjugate (infinityTraceMatrix F K ι b) i j := by
  have h := RingHom.map_adjugate
    (algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K) :
      ↥(infinityPolynomials F K) →+* ↥(infinityChartField F K))
    (infinityTraceMatrixPoly F K ι b)
  rw [infinityTraceMatrixPoly_map F K ι b] at h
  have h' := congrFun (congrFun h i) j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply] at h'
  exact h'

/-- 逐项恒等式：`algebraMap infinityDiscA * (M⁻¹) i j = algebraMap (infinityAdjugateCoeff i j)`。 -/
theorem infinityDisc_mul_inv_apply (i j : ι) :
    algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K)
        (infinityDiscA F K ι b) * (infinityTraceMatrix F K ι b)⁻¹ i j =
      algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K)
        (infinityAdjugateCoeff F K ι b i j) := by
  have h := congrFun (congrFun (infinityDisc_smul_inv_eq_adjugate F K ι b) i) j
  rw [Matrix.smul_apply, smul_eq_mul] at h
  rw [h, infinityAdjugateCoeff_spec]

/-! ## 5. `infinityDiscA · infinityDualBase j` 整 -/

/-- **核心（单基向量）**：`infinityDiscA · infinityDualBase j` 是整元素。 -/
theorem infinityDisc_mul_dualBase_mem (j : ι) :
    ∃ y : InfinityIntegers F K,
      (y : K) = algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K)
        (infinityDiscA F K ι b) • infinityDualBase F K ι b j := by
  classical
  refine ⟨∑ i, infinityAdjugateCoeff F K ι b i j • b i, ?_⟩
  rw [infinityCoe_sum_expansion, infinityDualBase, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [smul_smul, infinityDisc_mul_inv_apply]

/-! ## 6. 余不同的扩张 -/

/-- 迹对偶成员与基向量的迹落在 `A` 的像中。 -/
theorem infinityTrace_mul_basis_mem_range {x : K}
    (hx : x ∈ (@Submodule.traceDual ↥(infinityPolynomials F K) ↥(infinityChartField F K) K
      (InfinityIntegers F K)
      inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance inferInstance inferInstance
      (infinityChart_tower F K) inferInstance
      (1 : Submodule (InfinityIntegers F K) K)))
    (j : ι) :
    ∃ a : ↥(infinityPolynomials F K),
      algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K) a =
        Algebra.trace ↥(infinityChartField F K) K (x * (b j : K)) := by
  have ha : (algebraMap (InfinityIntegers F K) K (b j)) ∈
      (1 : Submodule (InfinityIntegers F K) K) :=
    Submodule.mem_one.mpr ⟨b j, rfl⟩
  have h := ((Submodule.mem_traceDual (A := ↥(infinityPolynomials F K))
    (K := ↥(infinityChartField F K))).mp hx)
    (algebraMap (InfinityIntegers F K) K (b j)) ha
  rw [Algebra.traceForm_apply] at h
  exact RingHom.mem_range.mp h

/-- 迹对偶成员的迹展开系数。 -/
noncomputable def infinityDualCoeff {x : K}
    (hx : x ∈ (@Submodule.traceDual ↥(infinityPolynomials F K) ↥(infinityChartField F K) K
      (InfinityIntegers F K)
      inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance inferInstance inferInstance
      (infinityChart_tower F K) inferInstance
      (1 : Submodule (InfinityIntegers F K) K)))
    (j : ι) : ↥(infinityPolynomials F K) :=
  Classical.choose (infinityTrace_mul_basis_mem_range F K ι b hx j)

theorem infinityDualCoeff_spec {x : K}
    (hx : x ∈ (@Submodule.traceDual ↥(infinityPolynomials F K) ↥(infinityChartField F K) K
      (InfinityIntegers F K)
      inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance inferInstance inferInstance
      (infinityChart_tower F K) inferInstance
      (1 : Submodule (InfinityIntegers F K) K)))
    (j : ι) :
    algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K)
        (infinityDualCoeff F K ι b hx j) =
      Algebra.trace ↥(infinityChartField F K) K (x * (b j : K)) :=
  Classical.choose_spec (infinityTrace_mul_basis_mem_range F K ι b hx j)

/-- 迹对偶成员是 `infinityDualBase` 的 `A`-线性组合。 -/
theorem infinityTraceDual_expansion {x : K}
    (hx : x ∈ (@Submodule.traceDual ↥(infinityPolynomials F K) ↥(infinityChartField F K) K
      (InfinityIntegers F K)
      inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance inferInstance inferInstance
      (infinityChart_tower F K) inferInstance
      (1 : Submodule (InfinityIntegers F K) K))) :
    x = ∑ j, algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K)
      (infinityDualCoeff F K ι b hx j) • infinityDualBase F K ι b j := by
  classical
  let c : ι → ↥(infinityPolynomials F K) := fun j => infinityDualCoeff F K ι b hx j
  change x = ∑ j, algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K) (c j) •
    infinityDualBase F K ι b j
  have hpair : ∀ k, Algebra.trace ↥(infinityChartField F K) K
      ((x - ∑ j, algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K) (c j) •
        infinityDualBase F K ι b j) * (b k : K)) = 0 := by
    intro k
    rw [sub_mul, map_sub, sub_eq_zero]
    have h1 : Algebra.trace ↥(infinityChartField F K) K (x * (b k : K)) =
        algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K) (c k) :=
      (infinityDualCoeff_spec F K ι b hx k).symm
    have h2 : Algebra.trace ↥(infinityChartField F K) K
        ((∑ j, algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K) (c j) •
          infinityDualBase F K ι b j) * (b k : K)) =
        algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K) (c k) := by
      rw [Finset.sum_mul, infinityTrace_sum_apply]
      have hterm : ∀ j, Algebra.trace ↥(infinityChartField F K) K
          ((algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K) (c j) •
            infinityDualBase F K ι b j) * (b k : K))
            = algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K) (c j) •
              (if k = j then 1 else 0) := by
        intro j
        rw [Algebra.smul_mul_assoc, map_smul, infinityDualBase_pairing]
      simp only [hterm]
      rw [Finset.sum_eq_single k
        (fun j _ hj => by rw [ite_eq_right (Ne.symm hj), smul_zero])
        (by intro hk; exact absurd (Finset.mem_univ k) hk)]
      simp
    rw [h1, h2]
  have hzero : x - ∑ j, algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K) (c j) •
      infinityDualBase F K ι b j = 0 := by
    refine (traceForm_nondegenerate ↥(infinityChartField F K) K).1 _ (fun z => ?_)
    have hfun : (Algebra.traceForm ↥(infinityChartField F K) K)
        (x - ∑ j, algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K) (c j) •
          infinityDualBase F K ι b j) = 0 := by
      apply LinearMap.ext_on_range (v := fun k => (b k : K)) (infinityBasisBase_span F K ι b)
      intro k
      rw [LinearMap.zero_apply, Algebra.traceForm_apply]
      exact hpair k
    have := DFunLike.congr_fun hfun z
    simpa using this
  exact sub_eq_zero.mp hzero

/-- 整元素组合的坐标展开（一般系数）。 -/
theorem infinityCoe_sum_smul (p : ι → ↥(infinityPolynomials F K))
    (y : ι → InfinityIntegers F K) :
    ((∑ j, p j • y j : InfinityIntegers F K) : K) =
      ∑ j, algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K) (p j) •
        (y j : K) := by
  change algebraMap (InfinityIntegers F K) K (∑ j, p j • y j) =
    ∑ j, algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K) (p j) • (y j : K)
  rw [map_sum (algebraMap (InfinityIntegers F K) K) (fun j => p j • y j) Finset.univ]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  show algebraMap (InfinityIntegers F K) K (p j • y j) =
    algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K) (p j) • (y j : K)
  rw [Algebra.smul_def, map_mul,
    ← IsScalarTower.algebraMap_apply ↥(infinityPolynomials F K) (InfinityIntegers F K) K,
    IsScalarTower.algebraMap_apply ↥(infinityPolynomials F K) ↥(infinityChartField F K) K,
    ← Algebra.smul_def]
  rfl

/-- **核心（迹对偶）**：`infinityDiscA` 把迹对偶 `1ᵛ` 映入 `B`。 -/
theorem infinityDisc_mul_traceDual_le {x : K}
    (hx : x ∈ (@Submodule.traceDual ↥(infinityPolynomials F K) ↥(infinityChartField F K) K
      (InfinityIntegers F K)
      inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance inferInstance inferInstance
      (infinityChart_tower F K) inferInstance
      (1 : Submodule (InfinityIntegers F K) K))) :
    ∃ y : InfinityIntegers F K,
      (y : K) = algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K)
        (infinityDiscA F K ι b) • x := by
  classical
  choose y hy using fun j => infinityDisc_mul_dualBase_mem F K ι b j
  refine ⟨∑ j, infinityDualCoeff F K ι b hx j • y j, ?_⟩
  rw [infinityCoe_sum_smul]
  conv_rhs => rw [infinityTraceDual_expansion F K ι b hx]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [hy j, smul_comm]

/-- **核心（分式理想形式）**：`infinityDiscA · (𝔇_∞)⁻¹ ⊆ O_{K,∞}`。 -/
theorem infinityDisc_mul_codifferent_le (x : K)
    (hx : x ∈ ((differentIdeal ↥(infinityPolynomials F K) (InfinityIntegers F K) :
      FractionalIdeal (InfinityIntegers F K)⁰ K))⁻¹) :
    ∃ y : InfinityIntegers F K,
      (y : K) = algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K)
        (infinityDiscA F K ι b) • x := by
  rw [← infinity_dual_one_eq_differentIdeal_inv F K] at hx
  have hx' : x ∈
      (@FractionalIdeal.dual ↥(infinityPolynomials F K) ↥(infinityChartField F K) K
        (InfinityIntegers F K)
        inferInstance inferInstance inferInstance inferInstance
        inferInstance inferInstance inferInstance inferInstance inferInstance
        (infinityChart_tower F K) inferInstance
        inferInstance inferInstance inferInstance inferInstance inferInstance
        inferInstance inferInstance inferInstance inferInstance
        (1 : FractionalIdeal (InfinityIntegers F K)⁰ K) :
          Submodule (InfinityIntegers F K) K) :=
    FractionalIdeal.mem_coeToSubmodule.mp hx
  rw [FractionalIdeal.coeToSubmodule_dual_one] at hx'
  exact infinityDisc_mul_traceDual_le F K ι b hx'

end InfinityDiscriminant

end

end FormalDerivative
