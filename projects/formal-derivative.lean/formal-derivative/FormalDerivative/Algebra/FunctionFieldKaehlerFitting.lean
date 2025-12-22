import FormalDerivative.Algebra.FittingMinors
import FormalDerivative.Algebra.FunctionFieldKaehlerMonogenic
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# 乘法表呈现的 0 阶 Fitting 理想零化 Kähler 微分模

设 `F` 为域，`K` 为函数域，`O_K = ringOfIntegers F K` 是 `F[X]` 在 `K` 中的整闭包。
取 `F[X]`-基 `b : Module.Basis ι F[X] O_K`（`ι` 有限），把乘法结构常数记为
`c (i j) k = b.repr (b i * b j) k ∈ F[X]`。

Kähler 微分模 `Ω[O_K⁄F]` 由 `n + 1` 个元素生成：各 `db_k = D (b k)` 与
`dX = D (algebraMap X)`。对每对 `(i, j)`，由 `d(b_i b_j)` 的 Leibniz 展开与
「乘法表展开再求导」两种算法可得一条关系

`Σ_k c (i j) k • db_k + (Σ_k (c (i j) k)' • b_k) • dX − b_i • db_j − b_j • db_i = 0`,

其中 `'` 是 `F[X]` 上的导数。把这些关系排成一个 `(Option ι) × (ι × ι)` 矩阵
（行 = 生成元、列 = 关系），其极大子式生成 0 阶 Fitting 理想，本文件证明该理想零化
`Ω[O_K⁄F]`。

这是 Noether 不同定理 Fitting 路线的第二步：把 `FittingMinors.lean` 的抽象 Fitting
界 `fittingIdealZero_le_annihilator` 接到具体的乘法表呈现上。

## 主要结果

- `kaehler_D_eq_sum`：`D x = (Σ_k c_k' • b_k) • dX + Σ_k c_k • db_k`；
- `mulPresentationEval_range_eq_top`：由 `db_k` 与 `dX` 定义的满射 `φ`；
- `eval_mulRelationVector`：每条乘法表关系在 `φ` 下的像为 `0`；
- `fittingIdealZero_mulPresentation_le_annihilator`：主定理。
-/

namespace FormalDerivative

open Polynomial FunctionField
open scoped Polynomial RatFunc nonZeroDivisors IntermediateField.algebraAdjoinAdjoin

noncomputable section

set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `dX = D (algebraMap X)`：`X` 在 `O_K` 中的像的 Kähler 微分。 -/
abbrev kaehlerDX : KaehlerDifferential F (ringOfIntegers F K) :=
  KaehlerDifferential.D F (ringOfIntegers F K)
    (algebraMap F[X] (ringOfIntegers F K) Polynomial.X)

/-- 由 `toSpanSingleton` 的线性性得到 `(a * b) • x = a • (b • x)`。 -/
theorem toSpanSingleton_mul_smul
    (x : KaehlerDifferential F (ringOfIntegers F K))
    (a b : ringOfIntegers F K) :
    (a * b) • x = a • (b • x) := by
  have h := (LinearMap.toSpanSingleton (ringOfIntegers F K)
    (KaehlerDifferential F (ringOfIntegers F K)) x).map_smul a b
  rw [LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply,
    smul_eq_mul] at h
  exact h

/-- `0 • x = 0`（经 `toSpanSingleton` 适配具体 `SMul` 实例）。 -/
theorem zero_smul_kaehler (x : KaehlerDifferential F (ringOfIntegers F K)) :
    (0 : ringOfIntegers F K) • x = 0 := by
  have h : (0 : ringOfIntegers F K) • x =
      (LinearMap.toSpanSingleton (ringOfIntegers F K)
        (KaehlerDifferential F (ringOfIntegers F K)) x) 0 := rfl
  rw [h, map_zero]

/-- 把 `x ∈ O_K` 写成 `F[X]`-坐标：`none` 位置是 `dX` 的系数，`some k` 位置是 `db_k`
的系数。 -/
def coordVector (b : Module.Basis ι F[X] (ringOfIntegers F K))
    (x : ringOfIntegers F K) : Option ι → ringOfIntegers F K
  | none => ∑ k, algebraMap F[X] (ringOfIntegers F K) (b.repr x k).derivative * b k
  | some k => algebraMap F[X] (ringOfIntegers F K) (b.repr x k)

/-- 满射 `φ : O_K^{Option ι} → Ω[O_K⁄F]`，把坐标向量映到
`v none • dX + Σ_k v (some k) • db_k`。 -/
def mulPresentationEval (b : Module.Basis ι F[X] (ringOfIntegers F K)) :
    (Option ι → ringOfIntegers F K) →ₗ[ringOfIntegers F K]
      KaehlerDifferential F (ringOfIntegers F K) :=
  LinearMap.toSpanSingleton (ringOfIntegers F K)
      (KaehlerDifferential F (ringOfIntegers F K)) (kaehlerDX F K) ∘ₗ
      LinearMap.proj (none : Option ι) +
    ∑ k, LinearMap.toSpanSingleton (ringOfIntegers F K)
        (KaehlerDifferential F (ringOfIntegers F K))
        (KaehlerDifferential.D F (ringOfIntegers F K) (b k)) ∘ₗ
        LinearMap.proj (some k)

@[simp]
theorem mulPresentationEval_apply (b : Module.Basis ι F[X] (ringOfIntegers F K))
    (v : Option ι → ringOfIntegers F K) :
    mulPresentationEval F K b v =
      v none • kaehlerDX F K +
        ∑ k, v (some k) • KaehlerDifferential.D F (ringOfIntegers F K) (b k) := by
  simp [mulPresentationEval, LinearMap.sum_apply, LinearMap.comp_apply]

@[simp]
theorem coordVector_none (b : Module.Basis ι F[X] (ringOfIntegers F K))
    (x : ringOfIntegers F K) :
    coordVector F K b x (none : Option ι) =
      ∑ k, algebraMap F[X] (ringOfIntegers F K) (b.repr x k).derivative * b k := rfl

@[simp]
theorem coordVector_some (b : Module.Basis ι F[X] (ringOfIntegers F K))
    (x : ringOfIntegers F K) (k : ι) :
    coordVector F K b x (some k) =
      algebraMap F[X] (ringOfIntegers F K) (b.repr x k) := rfl

/-- **坐标展开**：`D x = φ (coordVector b x)`。 -/
theorem kaehler_D_eq_sum (b : Module.Basis ι F[X] (ringOfIntegers F K))
    (x : ringOfIntegers F K) :
    KaehlerDifferential.D F (ringOfIntegers F K) x =
      mulPresentationEval F K b (coordVector F K b x) := by
  classical
  rw [mulPresentationEval_apply]
  simp only [coordVector_none, coordVector_some]
  conv_lhs => rw [← b.sum_repr x]
  rw [map_sum]
  have hstep : ∀ k,
      KaehlerDifferential.D F (ringOfIntegers F K) (b.repr x k • b k) =
        algebraMap F[X] (ringOfIntegers F K) (b.repr x k) •
            KaehlerDifferential.D F (ringOfIntegers F K) (b k) +
          (b k * algebraMap F[X] (ringOfIntegers F K) (b.repr x k).derivative) •
            kaehlerDX F K := by
    intro k
    rw [Algebra.smul_def, Derivation.leibniz,
      kaehler_D_algebraMap F K (b.repr x k),
      ← toSpanSingleton_mul_smul F K (kaehlerDX F K) (b k)
        (algebraMap F[X] (ringOfIntegers F K) (b.repr x k).derivative)]
  simp only [hstep]
  rw [Finset.sum_add_distrib]
  have hB : (∑ k, (b k * algebraMap F[X] (ringOfIntegers F K) (b.repr x k).derivative) •
        kaehlerDX F K) =
      (∑ k, algebraMap F[X] (ringOfIntegers F K) (b.repr x k).derivative * b k) •
        kaehlerDX F K := by
    have hsum : (∑ k, (b k * algebraMap F[X] (ringOfIntegers F K) (b.repr x k).derivative) •
          kaehlerDX F K) =
        ∑ k, (algebraMap F[X] (ringOfIntegers F K) (b.repr x k).derivative * b k) •
          kaehlerDX F K :=
      Finset.sum_congr rfl fun k _ => by rw [mul_comm]
    have h := map_sum (LinearMap.toSpanSingleton (ringOfIntegers F K)
      (KaehlerDifferential F (ringOfIntegers F K)) (kaehlerDX F K))
      (fun k => algebraMap F[X] (ringOfIntegers F K) (b.repr x k).derivative * b k)
      (Finset.univ)
    rw [LinearMap.toSpanSingleton_apply] at h
    exact hsum.trans h.symm
  rw [hB]
  exact add_comm _ _

/-- `φ` 是满射：`Ω[O_K⁄F]` 由 `D` 的像生成，而每个 `D x` 都在 `φ` 的像中。 -/
theorem mulPresentationEval_range_eq_top (b : Module.Basis ι F[X] (ringOfIntegers F K)) :
    LinearMap.range (mulPresentationEval F K b) = ⊤ := by
  classical
  rw [eq_top_iff, ← KaehlerDifferential.span_range_derivation, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  exact LinearMap.mem_range.mpr ⟨coordVector F K b x, (kaehler_D_eq_sum F K b x).symm⟩

/-- 生成元基向量 `Pi.single (some j) c` 在 `φ` 下的像为 `c • db_j`。 -/
theorem mulPresentationEval_single_some (b : Module.Basis ι F[X] (ringOfIntegers F K))
    (j : ι) (c : ringOfIntegers F K) :
    mulPresentationEval F K b (Pi.single (some j) c) =
      c • KaehlerDifferential.D F (ringOfIntegers F K) (b j) := by
  classical
  rw [mulPresentationEval_apply]
  have hnone : (Pi.single (some j) c : Option ι → ringOfIntegers F K) none = 0 :=
    Pi.single_eq_of_ne (i := some j) (i' := none) (by simp) c
  rw [hnone]
  rw [Finset.sum_eq_single j]
  · rw [Pi.single_eq_same, zero_smul_kaehler, zero_add]
  · intro k _ hk
    have hk' : (Pi.single (some j) c : Option ι → ringOfIntegers F K) (some k) = 0 :=
      Pi.single_eq_of_ne (M := fun _ => ringOfIntegers F K) (i := some j) (i' := some k)
        (by simpa using hk) c
    rw [hk', zero_smul_kaehler]
  · intro h
    exact (h (Finset.mem_univ j)).elim

/-- 乘法表关系向量：`coordVector (b i * b j)` 减去 `b_i • db_j` 与 `b_j • db_i`
对应坐标。 -/
def mulRelationVector (b : Module.Basis ι F[X] (ringOfIntegers F K)) (i j : ι) :
    Option ι → ringOfIntegers F K :=
  coordVector F K b (b i * b j) - Pi.single (some j) (b i) - Pi.single (some i) (b j)

/-- 每条乘法表关系在 `φ` 下的像为零。 -/
theorem eval_mulRelationVector (b : Module.Basis ι F[X] (ringOfIntegers F K)) (i j : ι) :
    mulPresentationEval F K b (mulRelationVector F K b i j) = 0 := by
  classical
  rw [mulRelationVector, map_sub, map_sub, ← kaehler_D_eq_sum,
    mulPresentationEval_single_some, mulPresentationEval_single_some,
    Derivation.leibniz]
  abel

/-- 乘法表关系矩阵：行索引为生成元 `Option ι`（`none` ↔ `dX`，`some k` ↔ `db_k`），
列索引为关系对 `ι × ι`。 -/
def multiplicationRelationMatrix (b : Module.Basis ι F[X] (ringOfIntegers F K)) :
    Matrix (Option ι) (ι × ι) (ringOfIntegers F K) :=
  fun o ij => mulRelationVector F K b ij.1 ij.2 o

/-- **主定理**：乘法表关系矩阵的 0 阶 Fitting 理想零化 Kähler 微分模 `Ω[O_K⁄F]`。 -/
theorem fittingIdealZero_mulPresentation_le_annihilator
    (b : Module.Basis ι F[X] (ringOfIntegers F K)) :
    fittingIdealZero (multiplicationRelationMatrix F K b) ≤
      Module.annihilator (ringOfIntegers F K)
        (KaehlerDifferential F (ringOfIntegers F K)) := by
  classical
  -- 关系像落在 `φ` 的核中
  have hrel : LinearMap.range (Matrix.mulVecLin (multiplicationRelationMatrix F K b)) ≤
      LinearMap.ker (mulPresentationEval F K b) := by
    rw [Matrix.range_mulVecLin, Submodule.span_le]
    rintro _ ⟨ij, rfl⟩
    exact LinearMap.mem_ker.mpr (eval_mulRelationVector F K b ij.1 ij.2)
  -- 由 `φ` 诱导出商模到 `Ω` 的满射
  have hsurj : Function.Surjective
      ((LinearMap.range (Matrix.mulVecLin (multiplicationRelationMatrix F K b))).liftQ
        (mulPresentationEval F K b) hrel) := by
    rw [← LinearMap.range_eq_top, Submodule.range_liftQ]
    exact mulPresentationEval_range_eq_top F K b
  -- 抽象 Fitting 界与满射的零化子单调性
  exact (fittingIdealZero_le_annihilator (multiplicationRelationMatrix F K b)).trans
    (LinearMap.annihilator_le_of_surjective _ hsurj)

end

end FormalDerivative
