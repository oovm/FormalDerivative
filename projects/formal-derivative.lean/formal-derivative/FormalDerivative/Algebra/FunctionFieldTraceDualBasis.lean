import FormalDerivative.Algebra.FunctionFieldDifferentTrace
import FormalDerivative.Algebra.FunctionFieldTraceIntegralityConverse
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Localization.Module
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# 整基与迹对偶基（消去 Kähler 零化假设：第一半）

设 `A = F[X]`、`k = F(X)`、`B = ringOfIntegers F K`（`K` 中的整闭包），
`b : Basis ι F[X] B` 是 `B` 的 `A`-基（记 `e_i = b i`）。本文件搭建「整基 + 迹对偶基」
基础设施，并把对偶基的整性/迹对偶成员性显式化。

主要交付：

1. `basisBase : Basis ι F(X) K`，`basisBase i = (b i : K)`：把整基张成到函数域。
2. `traceMatrix : Matrix ι ι K`，`traceMatrix i j = Tr(e_i e_j)`，并证其行列式非零。
3. `dualBase j = ∑ i, (traceMatrix⁻¹) i j • e_i`，并证迹配对
   `Tr(dualBase j * e_i) = δ_ij`。
4. 反变恒等式 `(x : K) * dualBase i = ∑ j, (b.repr (x * b j) i : K) • dualBase j`。
5. 不除扩张次数的恒等式 `∑ j, (b j : K) * dualBase j = 1`。
6. 对偶基落在迹对偶 `1ᵛ` 与不同理想逆 `𝔇⁻¹` 中。
7. 乘积整性：`δ ∈ 𝔇` 时 `δ · dualBase j ∈ B`。

迹配对使用 `traceForm F(X) K` 的非退化性（由 `K/F(X)` 有限可分）。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors Matrix
open Polynomial FunctionField

noncomputable section

set_option maxHeartbeats 2000000

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

section IntegralBasis

variable (ι : Type*) [Fintype ι] [DecidableEq ι]
  (b : Module.Basis ι F[X] (ringOfIntegers F K))

/-! ## 1. 同名 `F(X)`-基 -/

/-- 整基在 `F(X)` 上线性无关。 -/
theorem basisBase_linearIndependent : LinearIndependent F⟮X⟯ (fun i => (b i : K)) := by
  have hli_FX : LinearIndependent F[X] (fun i => (b i : K)) :=
    b.linearIndependent.map'
      (IsScalarTower.toAlgHom F[X] (ringOfIntegers F K) K).toLinearMap
      (by
        rw [LinearMap.ker_eq_bot]
        exact IsFractionRing.injective (ringOfIntegers F K) K)
  exact (LinearIndependent.iff_fractionRing (R := F[X]) (K := F⟮X⟯) (V := K)).mp hli_FX

/-- 由整基 `b` 得到的 `F(X)`-基：`basisBase i = (b i : K)`。 -/
noncomputable def basisBase : Module.Basis ι F⟮X⟯ K :=
  basisOfLinearIndependentOfCardEqFinrank' (K := F⟮X⟯) (V := K) (fun i => (b i : K))
    (basisBase_linearIndependent F K ι b)
    (by
      rw [IsFractionRing.finrank_eq F[X] F⟮X⟯ (ringOfIntegers F K) K,
        Module.finrank_eq_card_basis b])

@[simp]
theorem basisBase_apply (i : ι) : basisBase F K ι b i = (b i : K) := by
  simp [basisBase]

/-- 整基在 `F(X)` 上张成整个 `K`。 -/
theorem basisBase_span : Submodule.span F⟮X⟯ (Set.range (fun i => (b i : K))) = ⊤ := by
  rw [show (fun i => (b i : K)) = ⇑(basisBase F K ι b) from
    funext (fun i => (basisBase_apply F K ι b i).symm)]
  exact (basisBase F K ι b).span_eq

/-- 迹沿有限和的分配律（`ι` 上的求和）。 -/
theorem trace_sum_apply (f : ι → K) :
    Algebra.trace F⟮X⟯ K (∑ i, f i) = ∑ i, Algebra.trace F⟮X⟯ K (f i) := by
  rw [map_sum (Algebra.trace F⟮X⟯ K) f Finset.univ]

/-- 整基元素组合的坐标展开。 -/
theorem coe_sum_expansion (p : ι → F[X]) :
    ((∑ m, p m • b m : ringOfIntegers F K) : K) =
      ∑ m, algebraMap F[X] F⟮X⟯ (p m) • (b m : K) := by
  change algebraMap (ringOfIntegers F K) K (∑ m, p m • b m) =
    ∑ m, algebraMap F[X] F⟮X⟯ (p m) • (b m : K)
  rw [map_sum (algebraMap (ringOfIntegers F K) K) (fun m => p m • b m) Finset.univ]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  show algebraMap (ringOfIntegers F K) K (p m • b m) =
    algebraMap F[X] F⟮X⟯ (p m) • (b m : K)
  rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply F[X] (ringOfIntegers F K) K,
    IsScalarTower.algebraMap_apply F[X] F⟮X⟯ K, ← Algebra.smul_def]
  rfl

/-! ## 2. 迹矩阵 -/

/-- 迹矩阵 `M_{ij} = Tr(e_i e_j)`。 -/
noncomputable def traceMatrix : Matrix ι ι F⟮X⟯ :=
  fun i j => Algebra.trace F⟮X⟯ K ((b i : K) * (b j : K))

theorem traceMatrix_toMatrix :
    (Algebra.traceForm F⟮X⟯ K).toMatrix (basisBase F K ι b) = traceMatrix F K ι b := by
  ext i j
  rw [Algebra.traceForm_toMatrix, traceMatrix, basisBase_apply, basisBase_apply]

/-- 迹矩阵的行列式非零（迹型非退化）。 -/
theorem traceMatrix_det_ne_zero : (traceMatrix F K ι b).det ≠ 0 := by
  have h := det_traceForm_ne_zero (basisBase F K ι b)
  rwa [traceMatrix_toMatrix] at h

theorem traceMatrix_transpose : (traceMatrix F K ι b)ᵀ = traceMatrix F K ι b := by
  ext i j
  rw [Matrix.transpose_apply, traceMatrix, traceMatrix, mul_comm (b j : K) (b i : K)]

/-- `(M⁻¹)ᵀ * M = 1`（用 `M` 对称与 `M * M⁻¹ = 1`）。 -/
theorem traceMatrix_inv_transpose_mul :
    ((traceMatrix F K ι b)⁻¹)ᵀ * traceMatrix F K ι b = 1 := by
  have hdet : IsUnit (traceMatrix F K ι b).det :=
    isUnit_iff_ne_zero.mpr (traceMatrix_det_ne_zero F K ι b)
  calc ((traceMatrix F K ι b)⁻¹)ᵀ * traceMatrix F K ι b
      = ((traceMatrix F K ι b)⁻¹)ᵀ * (traceMatrix F K ι b)ᵀ := by
        rw [traceMatrix_transpose]
    _ = (traceMatrix F K ι b * (traceMatrix F K ι b)⁻¹)ᵀ := by
        rw [Matrix.transpose_mul]
    _ = (1 : Matrix ι ι F⟮X⟯)ᵀ := by
        congr 1
        exact Matrix.mul_nonsing_inv (traceMatrix F K ι b) hdet
    _ = 1 := Matrix.transpose_one

/-! ## 3. 对偶基 -/

/-- 迹对偶基 `e_j^∨ = ∑ i, (M⁻¹)_{ij} e_i`。 -/
noncomputable def dualBase : ι → K :=
  fun j => ∑ i, (traceMatrix F K ι b)⁻¹ i j • (b i : K)

/-- 迹配对：`Tr(e_j^∨ · e_i) = δ_{ij}`。 -/
theorem dualBase_pairing (j i : ι) :
    Algebra.trace F⟮X⟯ K (dualBase F K ι b j * (b i : K)) = if i = j then 1 else 0 := by
  classical
  have hexp : dualBase F K ι b j * (b i : K)
      = ∑ k, (traceMatrix F K ι b)⁻¹ k j • ((b k : K) * (b i : K)) := by
    rw [dualBase, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun k _ => by rw [smul_mul_assoc])
  rw [hexp, trace_sum_apply]
  have hterm : ∀ k,
      Algebra.trace F⟮X⟯ K ((traceMatrix F K ι b)⁻¹ k j • ((b k : K) * (b i : K))) =
        (traceMatrix F K ι b)⁻¹ k j * traceMatrix F K ι b k i := by
    intro k
    rw [map_smul, smul_eq_mul]
    rfl
  simp only [hterm]
  have hsum : (∑ k, (traceMatrix F K ι b)⁻¹ k j * (traceMatrix F K ι b) k i) =
      (((traceMatrix F K ι b)⁻¹)ᵀ * (traceMatrix F K ι b)) j i := by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl (fun k _ => by rw [Matrix.transpose_apply])
  rw [hsum, traceMatrix_inv_transpose_mul, Matrix.one_apply]
  by_cases h : i = j
  · simp [h]
  · simp [h, Ne.symm h]

/-! ## 4. 反变恒等式 -/

/-- 整元素乘以基向量后经 `b` 的坐标展开（提升到 `K`）。 -/
theorem coe_mul_basis_expansion (x : ringOfIntegers F K) (k : ι) :
    (x : K) * (b k : K) =
      ∑ m, algebraMap F[X] F⟮X⟯ (b.repr (x * b k) m) • (b m : K) := by
  conv_lhs => rw [show (x : K) * (b k : K) = algebraMap (ringOfIntegers F K) K (x * b k) from by
    rw [map_mul]
    rfl]
  conv_lhs => rw [show x * b k = ∑ m, b.repr (x * b k) m • b m from (b.sum_repr _).symm]
  exact coe_sum_expansion F K ι b (fun m => b.repr (x * b k) m)

/-- **恒等式 2（反变）**：`(x : K) * dualBase i = Σ j, (b.repr (x * b j) i : K) • dualBase j`。

证明：两边与所有整基元素 `b k` 作迹配对相等；由迹型非退化与整基张成得等式。 -/
theorem mul_dualBase_eq_sum (x : ringOfIntegers F K) (i : ι) :
    (x : K) * dualBase F K ι b i =
      ∑ j, algebraMap F[X] F⟮X⟯ (b.repr (x * b j) i) • dualBase F K ι b j := by
  classical
  have hpair : ∀ k, Algebra.trace F⟮X⟯ K
      (((x : K) * dualBase F K ι b i -
          ∑ j, algebraMap F[X] F⟮X⟯ (b.repr (x * b j) i) • dualBase F K ι b j) *
        (b k : K)) = 0 := by
    intro k
    rw [sub_mul, map_sub, sub_eq_zero]
    have h1 : Algebra.trace F⟮X⟯ K (((x : K) * dualBase F K ι b i) * (b k : K)) =
        algebraMap F[X] F⟮X⟯ (b.repr (x * b k) i) := by
      rw [show ((x : K) * dualBase F K ι b i) * (b k : K)
          = dualBase F K ι b i * ((x : K) * (b k : K)) from by ring,
        coe_mul_basis_expansion F K ι b x k, Finset.mul_sum, trace_sum_apply]
      have hterm : ∀ m, Algebra.trace F⟮X⟯ K
          (dualBase F K ι b i *
            (algebraMap F[X] F⟮X⟯ (b.repr (x * b k) m) • (b m : K)))
            = algebraMap F[X] F⟮X⟯ (b.repr (x * b k) m) • (if m = i then 1 else 0) := by
        intro m
        rw [mul_comm (dualBase F K ι b i), Algebra.smul_mul_assoc, map_smul,
          mul_comm (b m : K), dualBase_pairing]
      simp only [hterm]
      rw [Finset.sum_eq_single i
        (fun m _ hm => by rw [if_neg hm, smul_zero])
        (by intro hi; exact absurd (Finset.mem_univ i) hi)]
      simp
    have h2 : Algebra.trace F⟮X⟯ K
        ((∑ j, algebraMap F[X] F⟮X⟯ (b.repr (x * b j) i) • dualBase F K ι b j) * (b k : K)) =
        algebraMap F[X] F⟮X⟯ (b.repr (x * b k) i) := by
      rw [Finset.sum_mul, trace_sum_apply]
      have hterm : ∀ j, Algebra.trace F⟮X⟯ K
          ((algebraMap F[X] F⟮X⟯ (b.repr (x * b j) i) • dualBase F K ι b j) * (b k : K))
            = algebraMap F[X] F⟮X⟯ (b.repr (x * b j) i) • (if k = j then 1 else 0) := by
        intro j
        rw [Algebra.smul_mul_assoc, map_smul, dualBase_pairing]
      simp only [hterm]
      rw [Finset.sum_eq_single k
        (fun j _ hj => by rw [if_neg (Ne.symm hj), smul_zero])
        (by intro hk; exact absurd (Finset.mem_univ k) hk)]
      simp
    rw [h1, h2]
  have hzero : (x : K) * dualBase F K ι b i -
      ∑ j, algebraMap F[X] F⟮X⟯ (b.repr (x * b j) i) • dualBase F K ι b j = 0 := by
    refine (traceForm_nondegenerate F⟮X⟯ K).1 _ (fun z => ?_)
    have hfun : (Algebra.traceForm F⟮X⟯ K)
        ((x : K) * dualBase F K ι b i -
          ∑ j, algebraMap F[X] F⟮X⟯ (b.repr (x * b j) i) • dualBase F K ι b j) = 0 := by
      apply LinearMap.ext_on_range (v := fun k => (b k : K)) (basisBase_span F K ι b)
      intro k
      rw [LinearMap.zero_apply, Algebra.traceForm_apply]
      exact hpair k
    have := DFunLike.congr_fun hfun z
    simpa using this
  exact sub_eq_zero.mp hzero

/-! ## 5. 不除扩张次数的恒等式 -/

/-- 任一 `x : K` 乘以基向量后，用 `Algebra.leftMulMatrix` 的列展开。 -/
theorem mul_basis_eq_sum_leftMulMatrix (x : K) (j : ι) :
    x * (b j : K) = ∑ m, Algebra.leftMulMatrix (basisBase F K ι b) x m j • (b m : K) := by
  conv_lhs => rw [← (basisBase F K ι b).sum_repr (x * (b j : K))]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [basisBase_apply, Algebra.leftMulMatrix_eq_repr_mul, basisBase_apply]

/-- **恒等式 3（不除扩张次数）**：`Σ j, (b j : K) * dualBase j = 1`。

证明：对任意 `x`，`Tr(x · Σ j b_j · b_j^∨) = Σ j L_{jj} = Tr x`，其中 `L` 是
`x` 关于 `basisBase` 的左乘矩阵；再用迹型非退化。 -/
theorem sum_basis_mul_dualBase_eq_one :
    ∑ j, (b j : K) * dualBase F K ι b j = 1 := by
  classical
  have htr : ∀ x : K, Algebra.trace F⟮X⟯ K (x * (∑ j, (b j : K) * dualBase F K ι b j))
      = Algebra.trace F⟮X⟯ K x := by
    intro x
    have hx : x * (∑ j, (b j : K) * dualBase F K ι b j)
        = ∑ j, x * (b j : K) * dualBase F K ι b j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [hx, trace_sum_apply, Algebra.trace_eq_matrix_trace (basisBase F K ι b) x,
      Matrix.trace]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Matrix.diag_apply, mul_basis_eq_sum_leftMulMatrix F K ι b x j, Finset.sum_mul,
      trace_sum_apply]
    have hterm : ∀ m, Algebra.trace F⟮X⟯ K
        ((Algebra.leftMulMatrix (basisBase F K ι b) x m j • (b m : K)) *
          dualBase F K ι b j)
          = Algebra.leftMulMatrix (basisBase F K ι b) x m j • (if m = j then 1 else 0) := by
      intro m
      rw [Algebra.smul_mul_assoc, map_smul, mul_comm (b m : K), dualBase_pairing]
    simp only [hterm]
    rw [Finset.sum_eq_single j
      (fun m _ hm => by rw [if_neg hm, smul_zero])
      (by intro hj; exact absurd (Finset.mem_univ j) hj)]
    simp
  have hzero : (∑ j, (b j : K) * dualBase F K ι b j) - 1 = 0 := by
    refine (traceForm_nondegenerate F⟮X⟯ K).2 _ (fun x => ?_)
    rw [Algebra.traceForm_apply, mul_sub, mul_one, map_sub, sub_eq_zero]
    exact htr x
  exact sub_eq_zero.mp hzero

/-! ## 6. 余不同成员 -/

/-- 对偶基落入迹对偶 `1ᵛ = {x | Tr(x·O_K) ⊆ F[X]}`。 -/
theorem dualBase_mem_traceDual (j : ι) :
    dualBase F K ι b j ∈
      Submodule.traceDual F[X] F⟮X⟯ (1 : Submodule (ringOfIntegers F K) K) := by
  classical
  rw [Submodule.mem_traceDual]
  intro a ha
  obtain ⟨b', rfl⟩ := Submodule.mem_one.mp ha
  have hexp : algebraMap (ringOfIntegers F K) K b' =
      ∑ i, algebraMap F[X] F⟮X⟯ (b.repr b' i) • (b i : K) := by
    conv_lhs => rw [show b' = ∑ i, b.repr b' i • b i from (b.sum_repr b').symm]
    exact coe_sum_expansion F K ι b (fun i => b.repr b' i)
  rw [Algebra.traceForm_apply, hexp, Finset.mul_sum, trace_sum_apply]
  have hterm : ∀ i, Algebra.trace F⟮X⟯ K
      (dualBase F K ι b j * (algebraMap F[X] F⟮X⟯ (b.repr b' i) • (b i : K)))
        = algebraMap F[X] F⟮X⟯ (b.repr b' i) • (if i = j then 1 else 0) := by
    intro i
    rw [mul_comm (dualBase F K ι b j), Algebra.smul_mul_assoc, map_smul, mul_comm (b i : K),
      dualBase_pairing]
  simp only [hterm]
  rw [Finset.sum_eq_single j
    (fun i _ hi => by rw [if_neg hi, smul_zero])
    (by intro hj; exact absurd (Finset.mem_univ j) hj)]
  simp

/-- 对偶基落入不同理想的逆 `𝔇⁻¹`（分式理想）。 -/
theorem dualBase_mem_differentIdeal_inv (j : ι) :
    (dualBase F K ι b j) ∈
      ((differentIdeal F[X] (ringOfIntegers F K) :
        FractionalIdeal (ringOfIntegers F K)⁰ K))⁻¹ := by
  rw [← dual_one_eq_differentIdeal_inv F K]
  have hsub : (dualBase F K ι b j) ∈
      (FractionalIdeal.dual F[X] F⟮X⟯ (1 : FractionalIdeal (ringOfIntegers F K)⁰ K) :
        Submodule (ringOfIntegers F K) K) := by
    rw [FractionalIdeal.coeToSubmodule_dual_one F[X] F⟮X⟯ K (ringOfIntegers F K)]
    exact dualBase_mem_traceDual F K ι b j
  exact FractionalIdeal.mem_coeToSubmodule.mpr hsub

/-! ## 7. 乘积整性 -/

/-- **乘积整性**：`δ ∈ 𝔇` 时 `δ · dualBase j ∈ B`（即 `δ · e_j^∨` 整）。 -/
theorem delta_mul_dualBase_mem (δ : ringOfIntegers F K)
    (hδ : δ ∈ differentIdeal F[X] (ringOfIntegers F K)) (j : ι) :
    ∃ y : ringOfIntegers F K, (y : K) = (δ : K) * dualBase F K ι b j := by
  classical
  have hδfrac : (δ : K) ∈ (differentIdeal F[X] (ringOfIntegers F K) :
      FractionalIdeal (ringOfIntegers F K)⁰ K) := by
    rw [FractionalIdeal.mem_coeIdeal]
    exact ⟨δ, hδ, rfl⟩
  have hinv := dualBase_mem_differentIdeal_inv F K ι b j
  have hprod : (dualBase F K ι b j) * (δ : K) ∈
      (1 : FractionalIdeal (ringOfIntegers F K)⁰ K) :=
    (FractionalIdeal.mem_inv_iff (differentIdeal_coe_ne_zero F K)).mp hinv _ hδfrac
  obtain ⟨y, hy⟩ :=
    (FractionalIdeal.mem_one_iff (nonZeroDivisors (ringOfIntegers F K))).mp hprod
  exact ⟨y, by rw [mul_comm (δ : K)]; exact hy⟩

end IntegralBasis

end

end FormalDerivative
