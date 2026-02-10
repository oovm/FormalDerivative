import FormalDerivative.Algebra.FunctionFieldTraceDualBasis
import FormalDerivative.Algebra.FunctionFieldInfinityKaehlerTrace
import FormalDerivative.Algebra.FunctionFieldKaehlerAnnihilation
import Mathlib.RingTheory.Trace.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# 倒数图：整基 + 迹对偶基 ⇒ Kähler 零化

把 `FunctionFieldTraceDualBasis.lean`（整基与迹对偶基）与
`FunctionFieldKaehlerAnnihilation.lean`（不同理想零化 Kähler 微分模）整体镜像到
倒数图 `F[Y]`（`Y = X⁻¹`）：

* `A = ↥(infinityPolynomials F K)`（`≅ F[X]`），
* `k = ↥(infinityChartField F K)`（`= F(X)`），
* `B = InfinityIntegers F K`（`A` 在 `K` 中的整闭包）。

对整基 `b : Basis ι A B`（`e_i = b i`）建立 `infinityBasisBase`、`infinityTraceMatrix`、
`infinityDualBase` 及所有迹对偶恒等式，最后得到 `hann_inf_unconditional`：
无穷远不同理想 `𝔇_∞` 零化 `Ω[O_{K,∞}⁄F]` 模去 `O_{K,∞} · dY`。

## 与有限图版本的差异

1. 系数求导用倒数图链式法则 `kaehler_D_algebraMap_infinity`（`dY` 对应的求导是
   `infinityChartDerivative`，不是 `Polynomial.derivative`）。
2. 倒数图的隐性代数实例与 `infinityChart_tower` 只在默认透明度下 defeq，
   `Submodule.traceDual` / `FractionalIdeal.dual` 的实例参数全部用 `@` 显式钉住
   （传 `infinityChart_tower F K`），并开启 `backward.isDefEq.respectTransparency false`。
3. `KaehlerDifferential` 的 `SMul` 实例钻石照旧用局部显式引理处理。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors Matrix IntermediateField.algebraAdjoinAdjoin
open Polynomial FunctionField

noncomputable section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 800000
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
-- 倒数图的隐性代数实例与 `infinityChart_tower` 只在默认透明度下 defeq。
set_option backward.isDefEq.respectTransparency false

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

section InfinityIntegralBasis

variable (ι : Type*) [Fintype ι] [DecidableEq ι]
  (b : Module.Basis ι ↥(infinityPolynomials F K) (InfinityIntegers F K))

/-! ## 1. 倒数图上的同名 `F(Y)`-基 -/

/-- 整基在 `F(Y)` 上线性无关。 -/
theorem infinityBasisBase_linearIndependent :
    LinearIndependent ↥(infinityChartField F K) (fun i => (b i : K)) := by
  have hli_A : LinearIndependent ↥(infinityPolynomials F K) (fun i => (b i : K)) :=
    b.linearIndependent.map'
      (IsScalarTower.toAlgHom ↥(infinityPolynomials F K) (InfinityIntegers F K) K).toLinearMap
      (by
        rw [LinearMap.ker_eq_bot]
        exact IsFractionRing.injective (InfinityIntegers F K) K)
  exact (LinearIndependent.iff_fractionRing (R := ↥(infinityPolynomials F K))
    (K := ↥(infinityChartField F K)) (V := K)).mp hli_A

/-- 由整基 `b` 得到的 `F(Y)`-基：`infinityBasisBase i = (b i : K)`。 -/
noncomputable def infinityBasisBase : Module.Basis ι ↥(infinityChartField F K) K :=
  basisOfLinearIndependentOfCardEqFinrank' (K := ↥(infinityChartField F K)) (V := K)
    (fun i => (b i : K))
    (infinityBasisBase_linearIndependent F K ι b)
    (by
      rw [IsFractionRing.finrank_eq ↥(infinityPolynomials F K) ↥(infinityChartField F K)
        (InfinityIntegers F K) K,
        Module.finrank_eq_card_basis b])

@[simp]
theorem infinityBasisBase_apply (i : ι) :
    infinityBasisBase F K ι b i = (b i : K) := by
  simp [infinityBasisBase]

/-- 整基在 `F(Y)` 上张成整个 `K`。 -/
theorem infinityBasisBase_span :
    Submodule.span ↥(infinityChartField F K) (Set.range (fun i => (b i : K))) = ⊤ := by
  rw [show (fun i => (b i : K)) = ⇑(infinityBasisBase F K ι b) from
    funext (fun i => (infinityBasisBase_apply F K ι b i).symm)]
  exact (infinityBasisBase F K ι b).span_eq

/-- 迹沿有限和的分配律（`ι` 上的求和）。 -/
theorem infinityTrace_sum_apply (f : ι → K) :
    Algebra.trace ↥(infinityChartField F K) K (∑ i, f i) =
      ∑ i, Algebra.trace ↥(infinityChartField F K) K (f i) := by
  rw [map_sum (Algebra.trace ↥(infinityChartField F K) K) f Finset.univ]

/-- 整基元素组合的坐标展开（倒数图）。 -/
theorem infinityCoe_sum_expansion (p : ι → ↥(infinityPolynomials F K)) :
    ((∑ m, p m • b m : InfinityIntegers F K) : K) =
      ∑ m, algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K) (p m) • (b m : K) := by
  change algebraMap (InfinityIntegers F K) K (∑ m, p m • b m) =
    ∑ m, algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K) (p m) • (b m : K)
  rw [map_sum (algebraMap (InfinityIntegers F K) K) (fun m => p m • b m) Finset.univ]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  show algebraMap (InfinityIntegers F K) K (p m • b m) =
    algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K) (p m) • (b m : K)
  rw [Algebra.smul_def, map_mul,
    ← IsScalarTower.algebraMap_apply ↥(infinityPolynomials F K) (InfinityIntegers F K) K,
    IsScalarTower.algebraMap_apply ↥(infinityPolynomials F K) ↥(infinityChartField F K) K,
    ← Algebra.smul_def]
  rfl

/-! ## 2. 迹矩阵（倒数图） -/

/-- 迹矩阵 `M_{ij} = Tr(e_i e_j)`。 -/
noncomputable def infinityTraceMatrix : Matrix ι ι ↥(infinityChartField F K) :=
  fun i j => Algebra.trace ↥(infinityChartField F K) K ((b i : K) * (b j : K))

theorem infinityTraceMatrix_toMatrix :
    (Algebra.traceForm ↥(infinityChartField F K) K).toMatrix (infinityBasisBase F K ι b) =
      infinityTraceMatrix F K ι b := by
  ext i j
  rw [Algebra.traceForm_toMatrix, infinityTraceMatrix, infinityBasisBase_apply,
    infinityBasisBase_apply]

/-- 迹矩阵的行列式非零（迹型非退化）。 -/
theorem infinityTraceMatrix_det_ne_zero :
    (infinityTraceMatrix F K ι b).det ≠ 0 := by
  have h := det_traceForm_ne_zero (infinityBasisBase F K ι b)
  rwa [infinityTraceMatrix_toMatrix] at h

theorem infinityTraceMatrix_transpose :
    (infinityTraceMatrix F K ι b)ᵀ = infinityTraceMatrix F K ι b := by
  ext i j
  rw [Matrix.transpose_apply, infinityTraceMatrix, infinityTraceMatrix,
    mul_comm (b j : K) (b i : K)]

/-- `(M⁻¹)ᵀ * M = 1`（用 `M` 对称与 `M * M⁻¹ = 1`）。 -/
theorem infinityTraceMatrix_inv_transpose_mul :
    ((infinityTraceMatrix F K ι b)⁻¹)ᵀ * infinityTraceMatrix F K ι b = 1 := by
  have hdet : IsUnit (infinityTraceMatrix F K ι b).det :=
    isUnit_iff_ne_zero.mpr (infinityTraceMatrix_det_ne_zero F K ι b)
  calc ((infinityTraceMatrix F K ι b)⁻¹)ᵀ * infinityTraceMatrix F K ι b
      = ((infinityTraceMatrix F K ι b)⁻¹)ᵀ * (infinityTraceMatrix F K ι b)ᵀ := by
        rw [infinityTraceMatrix_transpose]
    _ = (infinityTraceMatrix F K ι b * (infinityTraceMatrix F K ι b)⁻¹)ᵀ := by
        rw [Matrix.transpose_mul]
    _ = (1 : Matrix ι ι ↥(infinityChartField F K))ᵀ := by
        congr 1
        exact Matrix.mul_nonsing_inv (infinityTraceMatrix F K ι b) hdet
    _ = 1 := Matrix.transpose_one

/-! ## 3. 对偶基（倒数图） -/

/-- 迹对偶基 `e_j^∨ = ∑ i, (M⁻¹)_{ij} e_i`。 -/
noncomputable def infinityDualBase : ι → K :=
  fun j => ∑ i, (infinityTraceMatrix F K ι b)⁻¹ i j • (b i : K)

/-- 迹配对：`Tr(e_j^∨ · e_i) = δ_{ij}`。 -/
theorem infinityDualBase_pairing (j i : ι) :
    Algebra.trace ↥(infinityChartField F K) K
      (infinityDualBase F K ι b j * (b i : K)) = if i = j then 1 else 0 := by
  classical
  have hexp : infinityDualBase F K ι b j * (b i : K)
      = ∑ k, (infinityTraceMatrix F K ι b)⁻¹ k j • ((b k : K) * (b i : K)) := by
    rw [infinityDualBase, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun k _ => by rw [smul_mul_assoc])
  rw [hexp, infinityTrace_sum_apply]
  have hterm : ∀ k,
      Algebra.trace ↥(infinityChartField F K) K
        ((infinityTraceMatrix F K ι b)⁻¹ k j • ((b k : K) * (b i : K))) =
        (infinityTraceMatrix F K ι b)⁻¹ k j * infinityTraceMatrix F K ι b k i := by
    intro k
    rw [map_smul, smul_eq_mul]
    rfl
  simp only [hterm]
  have hsum : (∑ k, (infinityTraceMatrix F K ι b)⁻¹ k j * (infinityTraceMatrix F K ι b) k i) =
      (((infinityTraceMatrix F K ι b)⁻¹)ᵀ * (infinityTraceMatrix F K ι b)) j i := by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl (fun k _ => by rw [Matrix.transpose_apply])
  rw [hsum, infinityTraceMatrix_inv_transpose_mul, Matrix.one_apply]
  by_cases h : i = j
  · simp [h]
  · simp [h, Ne.symm h]

/-! ## 4. 反变恒等式（倒数图） -/

/-- 整元素乘以基向量后经 `b` 的坐标展开（提升到 `K`）。 -/
theorem infinityCoe_mul_basis_expansion (x : InfinityIntegers F K) (k : ι) :
    (x : K) * (b k : K) =
      ∑ m, algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K)
        (b.repr (x * b k) m) • (b m : K) := by
  conv_lhs => rw [show (x : K) * (b k : K) = algebraMap (InfinityIntegers F K) K (x * b k) from by
    rw [map_mul]
    rfl]
  conv_lhs => rw [show x * b k = ∑ m, b.repr (x * b k) m • b m from (b.sum_repr _).symm]
  exact infinityCoe_sum_expansion F K ι b (fun m => b.repr (x * b k) m)

/-- **恒等式 2（反变，倒数图）**：
`(x : K) * dualBase i = Σ j, (b.repr (x * b j) i : K) • dualBase j`。 -/
theorem infinityMul_dualBase_eq_sum (x : InfinityIntegers F K) (i : ι) :
    (x : K) * infinityDualBase F K ι b i =
      ∑ j, algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K)
        (b.repr (x * b j) i) • infinityDualBase F K ι b j := by
  classical
  have hpair : ∀ k, Algebra.trace ↥(infinityChartField F K) K
      (((x : K) * infinityDualBase F K ι b i -
          ∑ j, algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K)
            (b.repr (x * b j) i) • infinityDualBase F K ι b j) *
        (b k : K)) = 0 := by
    intro k
    rw [sub_mul, map_sub, sub_eq_zero]
    have h1 : Algebra.trace ↥(infinityChartField F K) K
        (((x : K) * infinityDualBase F K ι b i) * (b k : K)) =
        algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K)
          (b.repr (x * b k) i) := by
      rw [show ((x : K) * infinityDualBase F K ι b i) * (b k : K)
          = infinityDualBase F K ι b i * ((x : K) * (b k : K)) from by ring,
        infinityCoe_mul_basis_expansion F K ι b x k, Finset.mul_sum, infinityTrace_sum_apply]
      have hterm : ∀ m, Algebra.trace ↥(infinityChartField F K) K
          (infinityDualBase F K ι b i *
            (algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K)
              (b.repr (x * b k) m) • (b m : K)))
            = algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K)
              (b.repr (x * b k) m) • (if m = i then 1 else 0) := by
        intro m
        rw [mul_comm (infinityDualBase F K ι b i), Algebra.smul_mul_assoc, map_smul,
          mul_comm (b m : K), infinityDualBase_pairing]
      simp only [hterm]
      rw [Finset.sum_eq_single i
        (fun m _ hm => by rw [if_neg hm, smul_zero])
        (by intro hi; exact absurd (Finset.mem_univ i) hi)]
      simp
    have h2 : Algebra.trace ↥(infinityChartField F K) K
        ((∑ j, algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K)
            (b.repr (x * b j) i) • infinityDualBase F K ι b j) * (b k : K)) =
        algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K)
          (b.repr (x * b k) i) := by
      rw [Finset.sum_mul, infinityTrace_sum_apply]
      have hterm : ∀ j, Algebra.trace ↥(infinityChartField F K) K
          ((algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K)
              (b.repr (x * b j) i) • infinityDualBase F K ι b j) * (b k : K))
            = algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K)
              (b.repr (x * b j) i) • (if k = j then 1 else 0) := by
        intro j
        rw [Algebra.smul_mul_assoc, map_smul, infinityDualBase_pairing]
      simp only [hterm]
      rw [Finset.sum_eq_single k
        (fun j _ hj => by rw [if_neg (Ne.symm hj), smul_zero])
        (by intro hk; exact absurd (Finset.mem_univ k) hk)]
      simp
    rw [h1, h2]
  have hzero : (x : K) * infinityDualBase F K ι b i -
      ∑ j, algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K)
        (b.repr (x * b j) i) • infinityDualBase F K ι b j = 0 := by
    refine (traceForm_nondegenerate ↥(infinityChartField F K) K).1 _ (fun z => ?_)
    have hfun : (Algebra.traceForm ↥(infinityChartField F K) K)
        ((x : K) * infinityDualBase F K ι b i -
          ∑ j, algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K)
            (b.repr (x * b j) i) • infinityDualBase F K ι b j) = 0 := by
      apply LinearMap.ext_on_range (v := fun k => (b k : K)) (infinityBasisBase_span F K ι b)
      intro k
      rw [LinearMap.zero_apply, Algebra.traceForm_apply]
      exact hpair k
    have := DFunLike.congr_fun hfun z
    simpa using this
  exact sub_eq_zero.mp hzero

/-! ## 5. 不除扩张次数的恒等式（倒数图） -/

/-- 任一 `x : K` 乘以基向量后，用 `Algebra.leftMulMatrix` 的列展开。 -/
theorem infinityMul_basis_eq_sum_leftMulMatrix (x : K) (j : ι) :
    x * (b j : K) = ∑ m, Algebra.leftMulMatrix (infinityBasisBase F K ι b) x m j • (b m : K) := by
  conv_lhs => rw [← (infinityBasisBase F K ι b).sum_repr (x * (b j : K))]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [infinityBasisBase_apply, Algebra.leftMulMatrix_eq_repr_mul, infinityBasisBase_apply]

/-- **恒等式 3（不除扩张次数，倒数图）**：`Σ j, (b j : K) * dualBase j = 1`。 -/
theorem infinitySum_basis_mul_dualBase_eq_one :
    ∑ j, (b j : K) * infinityDualBase F K ι b j = 1 := by
  classical
  have htr : ∀ x : K, Algebra.trace ↥(infinityChartField F K) K
      (x * (∑ j, (b j : K) * infinityDualBase F K ι b j))
      = Algebra.trace ↥(infinityChartField F K) K x := by
    intro x
    have hx : x * (∑ j, (b j : K) * infinityDualBase F K ι b j)
        = ∑ j, x * (b j : K) * infinityDualBase F K ι b j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [hx, infinityTrace_sum_apply,
      Algebra.trace_eq_matrix_trace (infinityBasisBase F K ι b) x, Matrix.trace]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Matrix.diag_apply, infinityMul_basis_eq_sum_leftMulMatrix F K ι b x j, Finset.sum_mul,
      infinityTrace_sum_apply]
    have hterm : ∀ m, Algebra.trace ↥(infinityChartField F K) K
        ((Algebra.leftMulMatrix (infinityBasisBase F K ι b) x m j • (b m : K)) *
          infinityDualBase F K ι b j)
          = Algebra.leftMulMatrix (infinityBasisBase F K ι b) x m j •
            (if m = j then 1 else 0) := by
      intro m
      rw [Algebra.smul_mul_assoc, map_smul, mul_comm (b m : K), infinityDualBase_pairing]
    simp only [hterm]
    rw [Finset.sum_eq_single j
      (fun m _ hm => by rw [if_neg hm, smul_zero])
      (by intro hj; exact absurd (Finset.mem_univ j) hj)]
    simp
  have hzero : (∑ j, (b j : K) * infinityDualBase F K ι b j) - 1 = 0 := by
    refine (traceForm_nondegenerate ↥(infinityChartField F K) K).2 _ (fun x => ?_)
    rw [Algebra.traceForm_apply, mul_sub, mul_one, map_sub, sub_eq_zero]
    exact htr x
  exact sub_eq_zero.mp hzero

/-! ## 6. 余不同成员（倒数图） -/

/-- 对偶基落入迹对偶 `1ᵛ = {x | Tr(x·O_{K,∞}) ⊆ F[Y]}`。 -/
theorem infinityDualBase_mem_traceDual (j : ι) :
    infinityDualBase F K ι b j ∈
      (@Submodule.traceDual ↥(infinityPolynomials F K) ↥(infinityChartField F K) K
        (InfinityIntegers F K)
        inferInstance inferInstance inferInstance inferInstance
        inferInstance inferInstance inferInstance inferInstance inferInstance
        (infinityChart_tower F K) inferInstance
        (1 : Submodule (InfinityIntegers F K) K)) := by
  classical
  rw [Submodule.mem_traceDual]
  intro a ha
  obtain ⟨b', rfl⟩ := Submodule.mem_one.mp ha
  have hexp : algebraMap (InfinityIntegers F K) K b' =
      ∑ i, algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K)
        (b.repr b' i) • (b i : K) := by
    conv_lhs => rw [show b' = ∑ i, b.repr b' i • b i from (b.sum_repr b').symm]
    exact infinityCoe_sum_expansion F K ι b (fun i => b.repr b' i)
  rw [Algebra.traceForm_apply, hexp, Finset.mul_sum, infinityTrace_sum_apply]
  have hterm : ∀ i, Algebra.trace ↥(infinityChartField F K) K
      (infinityDualBase F K ι b j *
        (algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K)
          (b.repr b' i) • (b i : K)))
        = algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K)
          (b.repr b' i) • (if i = j then 1 else 0) := by
    intro i
    rw [mul_comm (infinityDualBase F K ι b j), Algebra.smul_mul_assoc, map_smul,
      mul_comm (b i : K), infinityDualBase_pairing]
  simp only [hterm]
  rw [Finset.sum_eq_single j
    (fun i _ hi => by rw [if_neg hi, smul_zero])
    (by intro hj; exact absurd (Finset.mem_univ j) hj)]
  simp

/-- 对偶基落入倒数图不同理想的逆 `𝔇_∞⁻¹`（分式理想）。 -/
theorem infinityDualBase_mem_differentIdeal_inv (j : ι) :
    (infinityDualBase F K ι b j) ∈
      ((differentIdeal ↥(infinityPolynomials F K) (InfinityIntegers F K) :
        FractionalIdeal (InfinityIntegers F K)⁰ K))⁻¹ := by
  rw [← infinity_dual_one_eq_differentIdeal_inv F K]
  have hsub : (infinityDualBase F K ι b j) ∈
      (@FractionalIdeal.dual ↥(infinityPolynomials F K) ↥(infinityChartField F K) K
        (InfinityIntegers F K)
        inferInstance inferInstance inferInstance inferInstance
        inferInstance inferInstance inferInstance inferInstance inferInstance
        (infinityChart_tower F K) inferInstance
        inferInstance inferInstance inferInstance inferInstance inferInstance
        inferInstance inferInstance inferInstance inferInstance
        (1 : FractionalIdeal (InfinityIntegers F K)⁰ K) :
          Submodule (InfinityIntegers F K) K) := by
    rw [FractionalIdeal.coeToSubmodule_dual_one]
    exact infinityDualBase_mem_traceDual F K ι b j
  exact FractionalIdeal.mem_coeToSubmodule.mpr hsub

/-! ## 7. 乘积整性（倒数图） -/

/-- **乘积整性（倒数图）**：`δ ∈ 𝔇_∞` 时 `δ · dualBase j ∈ O_{K,∞}`。 -/
theorem infinityDelta_mul_dualBase_mem (δ : InfinityIntegers F K)
    (hδ : δ ∈ differentIdeal ↥(infinityPolynomials F K) (InfinityIntegers F K)) (j : ι) :
    ∃ y : InfinityIntegers F K, (y : K) = (δ : K) * infinityDualBase F K ι b j := by
  classical
  have hδfrac : (δ : K) ∈ (differentIdeal ↥(infinityPolynomials F K) (InfinityIntegers F K) :
      FractionalIdeal (InfinityIntegers F K)⁰ K) := by
    rw [FractionalIdeal.mem_coeIdeal]
    exact ⟨δ, hδ, rfl⟩
  have hinv := infinityDualBase_mem_differentIdeal_inv F K ι b j
  have hprod : (infinityDualBase F K ι b j) * (δ : K) ∈
      (1 : FractionalIdeal (InfinityIntegers F K)⁰ K) :=
    (FractionalIdeal.mem_inv_iff (infinity_differentIdeal_coe_ne_zero F K)).mp hinv _ hδfrac
  obtain ⟨y, hy⟩ :=
    (FractionalIdeal.mem_one_iff (nonZeroDivisors (InfinityIntegers F K))).mp hprod
  exact ⟨y, by rw [mul_comm (δ : K)]; exact hy⟩

end InfinityIntegralBasis

/-! ## 8. 不同理想零化 Kähler 微分模（倒数图） -/

section InfinityAnnihilation

local notation "D" => KaehlerDifferential.D F (InfinityIntegers F K)

/-- 倒数图的 `dY`：`Y = X⁻¹` 的微分。 -/
private noncomputable def infinityKaehlerDY : KaehlerDifferential F (InfinityIntegers F K) :=
  KaehlerDifferential.D F (InfinityIntegers F K)
    (algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K) (infinityChartX F K))

local notation "dY" => infinityKaehlerDY F K

/-- **不同理想零化 Kähler 微分模（倒数图）**：`δ ∈ 𝔇_∞` 时
`δ • D x ∈ O_{K,∞} · dY`。 -/
theorem infinityKaehler_annihilates_differentIdeal
    (δ : InfinityIntegers F K)
    (hδ : δ ∈ differentIdeal ↥(infinityPolynomials F K) (InfinityIntegers F K))
    (x : InfinityIntegers F K) :
    δ • KaehlerDifferential.D F (InfinityIntegers F K) x ∈
      Submodule.span (InfinityIntegers F K)
        { KaehlerDifferential.D F (InfinityIntegers F K)
            (algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K)
              (infinityChartX F K)) } := by
  classical
  -- 无穷远整数环在 `F[Y]` 上有限且自由（从而可取 `Module.finBasis`）
  haveI hFree : Module.Free ↥(infinityPolynomials F K) (InfinityIntegers F K) :=
    @IsIntegralClosure.module_free
      ↥(infinityPolynomials F K) ↥(infinityChartField F K)
      (inferInstance : CommRing ↥(infinityPolynomials F K))
      (inferInstance : Field ↥(infinityChartField F K))
      (inferInstance : Algebra ↥(infinityPolynomials F K) ↥(infinityChartField F K))
      (inferInstance : IsFractionRing ↥(infinityPolynomials F K) ↥(infinityChartField F K))
      K (inferInstance : Field K)
      (InfinityIntegers F K)
      (inferInstance : CommRing (InfinityIntegers F K))
      (inferInstance : Algebra ↥(infinityChartField F K) K)
      (inferInstance : Algebra ↥(infinityPolynomials F K) K)
      (infinityChart_tower F K)
      (inferInstance : Algebra (InfinityIntegers F K) K)
      (inferInstance : IsIntegralClosure (InfinityIntegers F K) ↥(infinityPolynomials F K) K)
      (inferInstance : Algebra ↥(infinityPolynomials F K) (InfinityIntegers F K))
      (inferInstance : IsScalarTower ↥(infinityPolynomials F K) (InfinityIntegers F K) K)
      (inferInstance : FiniteDimensional ↥(infinityChartField F K) K)
      (inferInstance : IsDomain ↥(infinityPolynomials F K))
      (inferInstance : Algebra.IsSeparable ↥(infinityChartField F K) K)
      (infinityChart_torsionFree F K)
      (inferInstance : IsPrincipalIdealRing ↥(infinityPolynomials F K))
  let ι := Fin (Module.finrank ↥(infinityPolynomials F K) (InfinityIntegers F K))
  haveI hFintype : Fintype ι := inferInstance
  haveI hDecEq : DecidableEq ι := inferInstance
  let b : Module.Basis ι ↥(infinityPolynomials F K) (InfinityIntegers F K) :=
    Module.finBasis ↥(infinityPolynomials F K) (InfinityIntegers F K)
  -- 对每个 `j`，取 `y_j ∈ O_{K,∞}` 使在 `K` 中 `y_j = δ · b_jᵛ`
  let y : ι → InfinityIntegers F K := fun j =>
    Classical.choose (infinityDelta_mul_dualBase_mem F K ι b δ hδ j)
  have hy : ∀ j, (y j : K) = (δ : K) * infinityDualBase F K ι b j := fun j =>
    Classical.choose_spec (infinityDelta_mul_dualBase_mem F K ι b δ hδ j)
  -- 乘法矩阵系数与 `dY` 系数
  let c : ι → ι → InfinityIntegers F K := fun i j =>
    algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K) (b.repr (x * b j) i)
  let e : ι → InfinityIntegers F K := fun j =>
    ∑ i, b i * algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K)
      (infinityChartDerivative F K (b.repr (x * b j) i))
  -- 系数到 `K` 的像
  have hcoe_c : ∀ (i j : ι),
      ((c i j : InfinityIntegers F K) : K)
      = algebraMap ↥(infinityChartField F K) K
          (algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K)
            (b.repr (x * b j) i)) := by
    intro i j
    show algebraMap (InfinityIntegers F K) K
        (algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K) (b.repr (x * b j) i))
      = algebraMap ↥(infinityChartField F K) K
          (algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K)
            (b.repr (x * b j) i))
    rw [← IsScalarTower.algebraMap_apply ↥(infinityPolynomials F K) (InfinityIntegers F K) K,
      IsScalarTower.algebraMap_apply ↥(infinityPolynomials F K) ↥(infinityChartField F K) K]

  -- 局部 `smul` 引理：`Ω[O_{K,∞}⁄F]` 的 `SMul` 实例由 `deriving` 单独给出，
  -- 与 `Module` 继承的实例不是同一个项，因此统一改用显式参数的版本。
  have smul_addΩ : ∀ (a : InfinityIntegers F K)
      (u v : KaehlerDifferential F (InfinityIntegers F K)),
      a • (u + v) = a • u + a • v := fun a u v => smul_add a u v
  have smul_smulΩ : ∀ (a b : InfinityIntegers F K)
      (u : KaehlerDifferential F (InfinityIntegers F K)),
      a • (b • u) = (a * b) • u := fun a b u => smul_smul a b u
  have sum_smulΩ : ∀ (f : ι → InfinityIntegers F K)
      (u : KaehlerDifferential F (InfinityIntegers F K)),
      (∑ i, f i) • u = ∑ i, f i • u := by
    intro f u
    exact Finset.sum_smul (f := f) (s := Finset.univ) (x := u)
  have smul_sumΩ : ∀ (a : InfinityIntegers F K)
      (f : ι → KaehlerDifferential F (InfinityIntegers F K)),
      a • (∑ i, f i) = ∑ i, a • f i := by
    intro a f
    exact Finset.smul_sum (f := f) (s := Finset.univ) (r := a)

  -- 步骤 1：乘法矩阵恒等式
  have hstep1 : ∀ j : ι, x * b j = ∑ i, c i j • b i := by
    intro j
    rw [← b.sum_repr (x * b j)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    show b.repr (x * b j) i • b i = c i j • b i
    rw [show c i j = algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K)
      (b.repr (x * b j) i) from rfl]
    exact Algebra.smul_def (R := ↥(infinityPolynomials F K)) (A := InfinityIntegers F K) _ _

  -- 步骤 2：取微分
  have hstep2 : ∀ j : ι, x • D (b j) + b j • D x
      = ∑ i, c i j • D (b i) + e j • dY := by
    intro j
    have h := congrArg D (hstep1 j)
    rw [Derivation.leibniz] at h
    rw [h]
    rw [map_sum]
    have hterm : ∀ i : ι,
        D (c i j • b i) = c i j • D (b i) + b i • D (c i j) := by
      intro i
      show D (c i j * b i) = c i j • D (b i) + b i • D (c i j)
      rw [Derivation.leibniz]
    rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib]
    congr 1
    have hterm2 : ∀ i : ι, b i • D (c i j)
        = (b i * algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K)
            (infinityChartDerivative F K (b.repr (x * b j) i))) • dY := by
      intro i
      dsimp only [c]
      rw [kaehler_D_algebraMap_infinity F K (b.repr (x * b j) i)]
      rw [smul_smulΩ (b i) (algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K)
        (infinityChartDerivative F K (b.repr (x * b j) i)))]
      rfl
    rw [Finset.sum_congr rfl (fun i _ => hterm2 i), ← sum_smulΩ]

  -- 步骤 3：乘以 `y_j` 后求和（左侧）
  have hLsum : ∀ j : ι, y j • (x • D (b j) + b j • D x)
      = (x * y j) • D (b j) + (y j * b j) • D x := by
    intro j
    rw [smul_addΩ (y j), smul_smulΩ (y j) x, smul_smulΩ (y j) (b j), mul_comm (y j) x]
  have hL : (∑ j, y j • (x • D (b j) + b j • D x))
      = (∑ j, (x * y j) • D (b j)) + (∑ j, y j * b j) • D x := by
    rw [Finset.sum_congr rfl (fun j _ => hLsum j), Finset.sum_add_distrib,
      ← sum_smulΩ]
  -- 步骤 3：右侧
  have hRsum : ∀ j : ι, y j • (∑ i, c i j • D (b i) + e j • dY)
      = (∑ i, (y j * c i j) • D (b i)) + (y j * e j) • dY := by
    intro j
    rw [smul_addΩ (y j), smul_sumΩ (y j)]
    congr 1
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [smul_smulΩ (y j) (c i j)]
    · rw [smul_smulΩ (y j) (e j)]
  have hR : (∑ j, y j • (∑ i, c i j • D (b i) + e j • dY))
      = (∑ i, (∑ j, y j * c i j) • D (b i)) + (∑ j, y j * e j) • dY := by
    rw [Finset.sum_congr rfl (fun j _ => hRsum j), Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      exact (Finset.sum_smul (f := fun j => y j * c i j) (s := Finset.univ)
        (x := D (b i))).symm
    · exact (Finset.sum_smul (f := fun j => y j * e j) (s := Finset.univ) (x := dY)).symm

  -- 步骤 4(a)：`Σ_j y_j · b_j = δ`
  have hsum_δ : (∑ j, y j * b j) = δ := by
    apply IsFractionRing.injective (InfinityIntegers F K) K
    rw [map_sum]
    simp only [map_mul]
    calc ∑ j, (y j : K) * (b j : K)
        = ∑ j, ((δ : K) * infinityDualBase F K ι b j) * (b j : K) := by
          refine Finset.sum_congr rfl (fun j _ => by rw [hy j])
      _ = (δ : K) * ∑ j, (b j : K) * infinityDualBase F K ι b j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => by ring)
      _ = (δ : K) * 1 := by rw [infinitySum_basis_mul_dualBase_eq_one F K ι b]
      _ = (δ : K) := by rw [mul_one]

  -- 步骤 4(b)：`Σ_j y_j · (b.repr (x * b_j) i) = x · y_i`
  have hmul : ∀ i : ι, (∑ j, y j * c i j) = x * y i := by
    intro i
    apply IsFractionRing.injective (InfinityIntegers F K) K
    rw [map_sum]
    simp only [map_mul]
    have hmul_eq : ((x : K) * infinityDualBase F K ι b i)
        = ∑ j, (algebraMap ↥(infinityChartField F K) K
            (algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K)
              (b.repr (x * b j) i))) *
            infinityDualBase F K ι b j := by
      rw [infinityMul_dualBase_eq_sum F K ι b x i]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      exact Algebra.smul_def (R := ↥(infinityChartField F K)) (A := K) _ _
    calc ∑ j, (y j : K) * (c i j : K)
        = ∑ j, ((δ : K) * infinityDualBase F K ι b j) *
            (algebraMap ↥(infinityChartField F K) K
              (algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K)
                (b.repr (x * b j) i))) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [hy j, hcoe_c i j]
      _ = (δ : K) * ∑ j, (algebraMap ↥(infinityChartField F K) K
            (algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K)
              (b.repr (x * b j) i))) * infinityDualBase F K ι b j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => by ring)
      _ = (δ : K) * ((x : K) * infinityDualBase F K ι b i) := by
          rw [← hmul_eq]
      _ = (x : K) * ((δ : K) * infinityDualBase F K ι b i) := by ring
      _ = (x : K) * (y i : K) := by rw [hy i]
      _ = ((x * y i : InfinityIntegers F K) : K) :=
          (map_mul (algebraMap (InfinityIntegers F K) K) x (y i)).symm

  -- 步骤 5：相消与结论
  have hfinal : δ • D x = (∑ j, y j * e j) • dY := by
    have hsum_eq : (∑ j, y j • (x • D (b j) + b j • D x))
        = ∑ j, y j • (∑ i, c i j • D (b i) + e j • dY) :=
      Finset.sum_congr rfl (fun j _ => by rw [hstep2 j])
    rw [hL, hR] at hsum_eq
    have hcongr : (∑ i, (∑ j, y j * c i j) • D (b i))
        = ∑ i, (x * y i) • D (b i) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hmul i]
    rw [hcongr] at hsum_eq
    rw [hsum_δ] at hsum_eq
    exact add_left_cancel hsum_eq
  rw [hfinal]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

/-- **无条件 `hann_inf`**：倒数图不同理想零化 `Ω[O_{K,∞}⁄F]` 模去 `O_{K,∞} · dY`。

签名与 `mason_classical_of_kaehler_annihilates_both` 的 `hann_inf` 假设逐字一致，
可直接代入。 -/
theorem hann_inf_unconditional :
    ∀ (δ : InfinityIntegers F K),
      δ ∈ differentIdeal ↥(infinityPolynomials F K) (InfinityIntegers F K) →
      ∀ b : InfinityIntegers F K,
        δ • KaehlerDifferential.D F (InfinityIntegers F K) b ∈
          Submodule.span (InfinityIntegers F K)
            { KaehlerDifferential.D F (InfinityIntegers F K)
                (algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K)
                  (infinityChartX F K)) } := by
  intro δ hδ b
  exact infinityKaehler_annihilates_differentIdeal F K δ hδ b

end InfinityAnnihilation

end

end FormalDerivative
