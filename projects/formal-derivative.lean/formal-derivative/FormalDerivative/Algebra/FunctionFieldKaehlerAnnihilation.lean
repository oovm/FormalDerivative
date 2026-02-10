import FormalDerivative.Algebra.FunctionFieldTraceDualBasis
import FormalDerivative.Algebra.FunctionFieldKaehlerMonogenic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# 整基 + 迹对偶基：不同理想零化 Kähler 微分模

本文件无条件证明
`differentIdeal F[X] O_K` 零化 `Ω[O_K⁄F]` 模去 `O_K · dX`，
即 `mason_classical_of_kaehler_annihilates_both` 中的假设 `hann_fin`。

取整基 `b`（`Module.finBasis`）及其迹对偶基 `bᵛ`（`dualBase`）。
对 `δ ∈ 𝔇`，乘积整性 `delta_mul_dualBase_mem` 给出 `y_j ∈ O_K`
满足在 `K` 中 `y_j = δ · b_jᵛ`。

对每个 `j` 用 `b` 展开 `x * b_j`，取微分 `D`，乘以 `y_j` 后对 `j` 求和。
两条迹对偶恒等式

* `Σ_j b_j · b_jᵛ = 1`（`sum_basis_mul_dualBase_eq_one`），
* `(x) * b_iᵛ = Σ_j (b.repr (x * b_j) i) · b_jᵛ`（`mul_dualBase_eq_sum`）

给出 `Σ_j y_j · b_j = δ` 与 `Σ_j y_j · (b.repr (x * b_j) i) = x · y_i`，
从而消去所有 `D (b_i)` 项，余下 `δ · D x ∈ O_K · dX`。
-/

namespace FormalDerivative

open Polynomial FunctionField
open scoped Polynomial RatFunc nonZeroDivisors

noncomputable section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 800000
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

local notation "D" => KaehlerDifferential.D F (ringOfIntegers F K)

local notation "dX" => KaehlerDifferential.D F (ringOfIntegers F K)
  (algebraMap F[X] (ringOfIntegers F K) Polynomial.X)

/-- **不同理想零化 Kähler 微分模**：`δ ∈ 𝔇` 时 `δ • D x ∈ O_K · dX`。 -/
theorem kaehler_annihilates_differentIdeal
    (δ : ringOfIntegers F K) (hδ : δ ∈ differentIdeal F[X] (ringOfIntegers F K))
    (x : ringOfIntegers F K) :
    δ • KaehlerDifferential.D F (ringOfIntegers F K) x ∈
      Submodule.span (ringOfIntegers F K)
        { KaehlerDifferential.D F (ringOfIntegers F K)
            (algebraMap F[X] (ringOfIntegers F K) Polynomial.X) } := by
  classical
  -- 整数环在 `F[X]` 上有限且自由（从而可取 `Module.finBasis`）
  haveI hTorsionK : Module.IsTorsionFree F[X] K :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      (FunctionField.algebraMap_injective F K)
  haveI hFinite : Module.Finite F[X] (ringOfIntegers F K) :=
    IsIntegralClosure.finite F[X] F⟮X⟯ K (ringOfIntegers F K)
  haveI hFree : Module.Free F[X] (ringOfIntegers F K) :=
    IsIntegralClosure.module_free F[X] F⟮X⟯ K (ringOfIntegers F K)
  let ι := Fin (Module.finrank F[X] (ringOfIntegers F K))
  haveI hFintype : Fintype ι := inferInstance
  haveI hDecEq : DecidableEq ι := inferInstance
  let b : Module.Basis ι F[X] (ringOfIntegers F K) :=
    Module.finBasis F[X] (ringOfIntegers F K)
  -- 对每个 `j`，取 `y_j ∈ O_K` 使在 `K` 中 `y_j = δ · b_jᵛ`
  let y : ι → ringOfIntegers F K := fun j =>
    Classical.choose (delta_mul_dualBase_mem F K ι b δ hδ j)
  have hy : ∀ j, (y j : K) = (δ : K) * dualBase F K ι b j := fun j =>
    Classical.choose_spec (delta_mul_dualBase_mem F K ι b δ hδ j)
  -- 乘法矩阵系数与 `dX` 系数
  let c : ι → ι → ringOfIntegers F K := fun i j =>
    algebraMap F[X] (ringOfIntegers F K) (b.repr (x * b j) i)
  let e : ι → ringOfIntegers F K := fun j =>
    ∑ i, b i * algebraMap F[X] (ringOfIntegers F K) ((b.repr (x * b j) i).derivative)
  -- 系数到 `K` 的像
  have hcoe_c : ∀ (i j : ι), ((c i j : ringOfIntegers F K) : K)
      = algebraMap F⟮X⟯ K (algebraMap F[X] F⟮X⟯ (b.repr (x * b j) i)) := by
    intro i j
    show algebraMap (ringOfIntegers F K) K
        (algebraMap F[X] (ringOfIntegers F K) (b.repr (x * b j) i))
      = algebraMap F⟮X⟯ K (algebraMap F[X] F⟮X⟯ (b.repr (x * b j) i))
    rw [← IsScalarTower.algebraMap_apply F[X] (ringOfIntegers F K) K,
      IsScalarTower.algebraMap_apply F[X] F⟮X⟯ K]

  -- 局部 `smul` 引理：`Ω[O_K⁄F]` 的 `SMul` 实例由 `deriving` 单独给出，
  -- 与 `Module` 继承的实例不是同一个项，因此统一改用显式参数的版本。
  have smul_addΩ : ∀ (a : ringOfIntegers F K)
      (u v : KaehlerDifferential F (ringOfIntegers F K)),
      a • (u + v) = a • u + a • v := fun a u v => smul_add a u v
  have smul_smulΩ : ∀ (a b : ringOfIntegers F K)
      (u : KaehlerDifferential F (ringOfIntegers F K)),
      a • (b • u) = (a * b) • u := fun a b u => smul_smul a b u
  have sum_smulΩ : ∀ (f : ι → ringOfIntegers F K)
      (u : KaehlerDifferential F (ringOfIntegers F K)),
      (∑ i, f i) • u = ∑ i, f i • u := by
    intro f u
    exact Finset.sum_smul (f := f) (s := Finset.univ) (x := u)
  have smul_sumΩ : ∀ (a : ringOfIntegers F K)
      (f : ι → KaehlerDifferential F (ringOfIntegers F K)),
      a • (∑ i, f i) = ∑ i, a • f i := by
    intro a f
    exact Finset.smul_sum (f := f) (s := Finset.univ) (r := a)

  -- 步骤 1：乘法矩阵恒等式
  have hstep1 : ∀ j : ι, x * b j = ∑ i, c i j • b i := by
    intro j
    rw [← b.sum_repr (x * b j)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    show b.repr (x * b j) i • b i = c i j • b i
    rw [show c i j = algebraMap F[X] (ringOfIntegers F K) (b.repr (x * b j) i) from rfl]
    exact Algebra.smul_def (R := F[X]) (A := ringOfIntegers F K) _ _

  -- 步骤 2：取微分
  have hstep2 : ∀ j : ι, x • D (b j) + b j • D x
      = ∑ i, c i j • D (b i) + e j • dX := by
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
        = (b i * algebraMap F[X] (ringOfIntegers F K) ((b.repr (x * b j) i).derivative)) • dX := by
      intro i
      dsimp only [c]
      rw [kaehler_D_algebraMap F K (b.repr (x * b j) i)]
      rw [smul_smulΩ (b i) (algebraMap F[X] (ringOfIntegers F K) ((b.repr (x * b j) i).derivative))]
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
  have hRsum : ∀ j : ι, y j • (∑ i, c i j • D (b i) + e j • dX)
      = (∑ i, (y j * c i j) • D (b i)) + (y j * e j) • dX := by
    intro j
    rw [smul_addΩ (y j), smul_sumΩ (y j)]
    congr 1
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [smul_smulΩ (y j) (c i j)]
    · rw [smul_smulΩ (y j) (e j)]
  have hR : (∑ j, y j • (∑ i, c i j • D (b i) + e j • dX))
      = (∑ i, (∑ j, y j * c i j) • D (b i)) + (∑ j, y j * e j) • dX := by
    rw [Finset.sum_congr rfl (fun j _ => hRsum j), Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      exact (Finset.sum_smul (f := fun j => y j * c i j) (s := Finset.univ)
        (x := D (b i))).symm
    · exact (Finset.sum_smul (f := fun j => y j * e j) (s := Finset.univ) (x := dX)).symm

  -- 步骤 4(a)：`Σ_j y_j · b_j = δ`
  have hsum_δ : (∑ j, y j * b j) = δ := by
    apply IsFractionRing.injective (ringOfIntegers F K) K
    rw [map_sum]
    simp only [map_mul]
    calc ∑ j, (y j : K) * (b j : K)
        = ∑ j, ((δ : K) * dualBase F K ι b j) * (b j : K) := by
          refine Finset.sum_congr rfl (fun j _ => by rw [hy j])
      _ = (δ : K) * ∑ j, (b j : K) * dualBase F K ι b j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => by ring)
      _ = (δ : K) * 1 := by rw [sum_basis_mul_dualBase_eq_one F K ι b]
      _ = (δ : K) := by rw [mul_one]

  -- 步骤 4(b)：`Σ_j y_j · (b.repr (x * b_j) i) = x · y_i`
  have hmul : ∀ i : ι, (∑ j, y j * c i j) = x * y i := by
    intro i
    apply IsFractionRing.injective (ringOfIntegers F K) K
    rw [map_sum]
    simp only [map_mul]
    have hmul_eq : ((x : K) * dualBase F K ι b i)
        = ∑ j, (algebraMap F⟮X⟯ K (algebraMap F[X] F⟮X⟯ (b.repr (x * b j) i))) *
            dualBase F K ι b j := by
      rw [mul_dualBase_eq_sum F K ι b x i]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      exact Algebra.smul_def (R := F⟮X⟯) (A := K) _ _
    calc ∑ j, (y j : K) * (c i j : K)
        = ∑ j, ((δ : K) * dualBase F K ι b j) *
            (algebraMap F⟮X⟯ K (algebraMap F[X] F⟮X⟯ (b.repr (x * b j) i))) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [hy j, hcoe_c i j]
      _ = (δ : K) * ∑ j, (algebraMap F⟮X⟯ K (algebraMap F[X] F⟮X⟯ (b.repr (x * b j) i))) *
            dualBase F K ι b j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => by ring)
      _ = (δ : K) * ((x : K) * dualBase F K ι b i) := by
          rw [← hmul_eq]
      _ = (x : K) * ((δ : K) * dualBase F K ι b i) := by ring
      _ = (x : K) * (y i : K) := by rw [hy i]
      _ = ((x * y i : ringOfIntegers F K) : K) :=
          (map_mul (algebraMap (ringOfIntegers F K) K) x (y i)).symm

  -- 步骤 5：相消与结论
  have hfinal : δ • D x = (∑ j, y j * e j) • dX := by
    have hsum_eq : (∑ j, y j • (x • D (b j) + b j • D x))
        = ∑ j, y j • (∑ i, c i j • D (b i) + e j • dX) :=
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

/-- **无条件 `hann_fin`**：不同理想零化 `Ω[O_K⁄F]` 模去 `O_K · dX`。

签名与 `mason_classical_of_kaehler_annihilates_both` 的 `hann_fin` 假设逐字一致，
可直接代入。 -/
theorem hann_fin_unconditional :
    ∀ (δ : ringOfIntegers F K), δ ∈ differentIdeal F[X] (ringOfIntegers F K) →
      ∀ b : ringOfIntegers F K,
        δ • KaehlerDifferential.D F (ringOfIntegers F K) b ∈
          Submodule.span (ringOfIntegers F K)
            { KaehlerDifferential.D F (ringOfIntegers F K)
                (algebraMap F[X] (ringOfIntegers F K) Polynomial.X) } := by
  intro δ hδ b
  exact kaehler_annihilates_differentIdeal F K δ hδ b

end

end FormalDerivative
