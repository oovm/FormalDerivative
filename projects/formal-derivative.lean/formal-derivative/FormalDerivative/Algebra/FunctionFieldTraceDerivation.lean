import FormalDerivative.Algebra.FunctionFieldDerivativeOrder
import Mathlib.RingTheory.Trace.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.FieldTheory.RatFunc.Basic

/-!
# 迹与导子交换（去 conductor 损失第一块）

对有限可分 `K/F(X)`、导子 `D = d/dX`，本文件证明

`D (Tr_{K/F(X)} x) = Tr_{K/F(X)} (D x)`

以及乘积形式

`D (Tr (z * b)) = Tr (D z * b) + Tr (z * D b)`。

这是去掉 `mason_conductorized_full_general` 中 `2·div(cond)` 损失的第一步：Mathlib 的
`differentIdeal A B` 由迹对偶定义（`coeIdeal_differentIdeal`），故要证 `D z ∈ 𝔇⁻¹`
只需证 `Tr (D z * b) ∈ F[X]`（`∀ b ∈ O_K`）；上述乘积形式给出其中的对称部分

`Tr (D z * b) + Tr (z * D b) = D (Tr (z * b)) ∈ F[X]`。

反对称部分 `Tr (D z * b) - Tr (z * D b) ∈ F[X]` 不在本文件范围内。

## 一般代数引理

设 `b` 是 `K` 的 `R`-基，`D : K → K` 是加法导子，`dR : R → R` 满足
`D (algebraMap r) = algebraMap (dR r)`，且 `algebraMap` 单射。记 `λ_i(y) = b.repr y i`。
由 `D (x * b i) = D x * b i + x * D (b i)` 的两侧展开并取 `λ_i`：

`λ_i(Dx·b i) + λ_i(x·D b i) = dR(λ_i(x·b i)) + Σ j, λ_j(x·b i)·λ_i(D b j)`。

对 `i` 求和后，右端双重和满足
`Σ i Σ j λ_j(x·b i)·λ_i(D b j) = Σ j λ_j(x·D b j)`（对每个 `j` 用 `D b j` 的坐标展开），
与左端第二项相同，相消即得 `dR(Tr x) = Tr(D x)`。

## 函数域特化

`K` 不是 `F[X]`-有限模，`Algebra.trace F[X] K` 会落到无基回退而恒为零；必须取
`R = F⟮X⟯`（Mathlib 的 `differentIdeal` 内部迹对偶用的正是 `L → FractionRing A`）。
Mathlib 没有有理函数域导数，故用 `num/denom` 显式定义 `ratFuncDerivative`，并用商法则
证明它与 `D` 在 `F(X)` 上相容。
-/

namespace FormalDerivative

open Polynomial
open scoped Polynomial RatFunc Matrix

noncomputable section

/-! ## 一般交换环版本 -/

section GeneralTrace

variable {R K ι : Type*} [CommRing R] [CommRing K] [Algebra R K]
  [Fintype ι] [DecidableEq ι]

/-- 由 `hDmap`、`algebraMap` 单射与 `D` 的加法性，`dR` 自动可加。 -/
private theorem dR_add (D : K → K) (dR : R → R) (hD : IsDerivation D)
    (hDmap : ∀ r : R, D (algebraMap R K r) = algebraMap R K (dR r))
    (hinj : Function.Injective (algebraMap R K)) (a b : R) :
    dR (a + b) = dR a + dR b := by
  apply hinj
  calc algebraMap R K (dR (a + b))
      = D (algebraMap R K (a + b)) := (hDmap (a + b)).symm
    _ = D (algebraMap R K a + algebraMap R K b) := by rw [map_add]
    _ = D (algebraMap R K a) + D (algebraMap R K b) := hD.map_add _ _
    _ = algebraMap R K (dR a) + algebraMap R K (dR b) := by rw [hDmap a, hDmap b]
    _ = algebraMap R K (dR a + dR b) := (map_add (algebraMap R K) (dR a) (dR b)).symm

/-- `dR 0 = 0`。 -/
private theorem dR_zero (D : K → K) (dR : R → R) (hD : IsDerivation D)
    (hDmap : ∀ r : R, D (algebraMap R K r) = algebraMap R K (dR r))
    (hinj : Function.Injective (algebraMap R K)) :
    dR 0 = 0 := by
  apply hinj
  rw [← hDmap 0]
  simp [hD.map_zero]

/-- `dR` 把有限和送到和。 -/
private theorem dR_sum (D : K → K) (dR : R → R) (hD : IsDerivation D)
    (hDmap : ∀ r : R, D (algebraMap R K r) = algebraMap R K (dR r))
    (hinj : Function.Injective (algebraMap R K)) {α : Type*} (s : Finset α) (f : α → R) :
    dR (s.sum f) = s.sum (fun i => dR (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, dR_zero D dR hD hDmap hinj]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, dR_add D dR hD hDmap hinj, ih]

/-- `algebraMap r * z` 的坐标：`λ_i (algebraMap r * z) = r * λ_i z`。 -/
private theorem repr_algebraMap_mul (b : Module.Basis ι R K) (r : R) (z : K) (i : ι) :
    b.repr (algebraMap R K r * z) i = r * b.repr z i := by
  rw [← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul]

/-- 基元素上的坐标：`λ_i (algebraMap r * b j) = if i = j then r else 0`。 -/
private theorem repr_algebraMap_mul_basis (b : Module.Basis ι R K) (r : R) (j i : ι) :
    b.repr (algebraMap R K r * b j) i = if i = j then r else 0 := by
  rw [repr_algebraMap_mul, Module.Basis.repr_self]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, Finsupp.single_eq_same, mul_one]
  · rw [if_neg hij, Finsupp.single_eq_of_ne hij, mul_zero]

/-- **逐坐标恒等式 (★)**：
`λ_i(Dx·b i) + λ_i(x·D b i) = dR(λ_i(x·b i)) + Σ j, λ_j(x·b i)·λ_i(D b j)`。 -/
private theorem repr_derivation_identity (b : Module.Basis ι R K) (D : K → K) (dR : R → R)
    (hD : IsDerivation D) (hDmap : ∀ r : R, D (algebraMap R K r) = algebraMap R K (dR r))
    (y : K) (i : ι) :
    b.repr (D y * b i) i + b.repr (y * D (b i)) i =
      dR (b.repr (y * b i) i) +
        ∑ j, b.repr (y * b i) j * b.repr (D (b j)) i := by
  classical
  have hexp : y * b i = ∑ j, algebraMap R K (b.repr (y * b i) j) * b j := by
    conv_lhs => rw [← b.sum_repr (y * b i)]
    exact Finset.sum_congr rfl (fun j _ => Algebra.smul_def _ _)
  have hDexp : D (y * b i) = ∑ j, (algebraMap R K (dR (b.repr (y * b i) j)) * b j
      + algebraMap R K (b.repr (y * b i) j) * D (b j)) := by
    conv_lhs => rw [hexp]
    rw [IsDerivation.map_sum D hD]
    exact Finset.sum_congr rfl (fun j _ => by rw [hD.map_mul, hDmap])
  calc b.repr (D y * b i) i + b.repr (y * D (b i)) i
      = b.repr (D y * b i + y * D (b i)) i := by rw [map_add, Finsupp.add_apply]
    _ = b.repr (D (y * b i)) i := by rw [← hD.map_mul y (b i)]
    _ = b.repr (∑ j, (algebraMap R K (dR (b.repr (y * b i) j)) * b j
          + algebraMap R K (b.repr (y * b i) j) * D (b j))) i := by rw [hDexp]
    _ = ∑ j, b.repr (algebraMap R K (dR (b.repr (y * b i) j)) * b j
          + algebraMap R K (b.repr (y * b i) j) * D (b j)) i := by
        rw [map_sum]
        simp
    _ = ∑ j, ((if i = j then dR (b.repr (y * b i) j) else 0)
          + b.repr (y * b i) j * b.repr (D (b j)) i) := by
        exact Finset.sum_congr rfl (fun j _ => by
          rw [map_add, Finsupp.add_apply, repr_algebraMap_mul_basis, repr_algebraMap_mul])
    _ = dR (b.repr (y * b i) i) +
          ∑ j, b.repr (y * b i) j * b.repr (D (b j)) i := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
        simp

/-- **双重和相消**：对每个 `j`，`Σ i, λ_j(x·b i)·λ_i(D b j) = λ_j(x·D b j)`。 -/
private theorem repr_telescoping (b : Module.Basis ι R K) (D : K → K) (y : K) (j : ι) :
    (∑ i, b.repr (y * b i) j * b.repr (D (b j)) i) = b.repr (y * D (b j)) j := by
  classical
  have hDj : D (b j) = ∑ i, algebraMap R K (b.repr (D (b j)) i) * b i := by
    conv_lhs => rw [← b.sum_repr (D (b j))]
    exact Finset.sum_congr rfl (fun i _ => Algebra.smul_def _ _)
  have hmul : y * D (b j) = ∑ i, algebraMap R K (b.repr (D (b j)) i) * (y * b i) := by
    conv_lhs => rw [hDj]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [hmul, map_sum]
  simp
  exact Finset.sum_congr rfl (fun i _ => by
    rw [repr_algebraMap_mul]
    ring)

/-- **迹与导子交换**（一般交换环 + 基版本）：
`dR (Tr x) = Tr (D x)`。 -/
theorem dR_trace_eq_trace_derivation
    (b : Module.Basis ι R K) (D : K → K) (dR : R → R)
    (hD : IsDerivation D)
    (hDmap : ∀ r : R, D (algebraMap R K r) = algebraMap R K (dR r))
    (hinj : Function.Injective (algebraMap R K)) (x : K) :
    dR (Algebra.trace R K x) = Algebra.trace R K (D x) := by
  classical
  have htrace : ∀ y : K, Algebra.trace R K y = ∑ i, b.repr (y * b i) i := by
    intro y
    rw [Algebra.trace_eq_matrix_trace b y, Matrix.trace]
    simp only [Matrix.diag_apply]
    exact Finset.sum_congr rfl (fun i _ => Algebra.leftMulMatrix_eq_repr_mul b y i i)
  have hsummed : (∑ i, b.repr (D x * b i) i) + (∑ i, b.repr (x * D (b i)) i)
      = (∑ i, dR (b.repr (x * b i) i))
        + (∑ i, ∑ j, b.repr (x * b i) j * b.repr (D (b j)) i) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => repr_derivation_identity b D dR hD hDmap x i)
  have htel : (∑ i, ∑ j, b.repr (x * b i) j * b.repr (D (b j)) i)
      = ∑ i, b.repr (x * D (b i)) i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun j _ => repr_telescoping b D x j)
  have h12 : (∑ i, b.repr (D x * b i) i) = ∑ i, dR (b.repr (x * b i) i) := by
    have h := hsummed
    rw [htel] at h
    exact add_right_cancel h
  calc dR (Algebra.trace R K x)
      = dR (∑ i, b.repr (x * b i) i) := by rw [htrace x]
    _ = ∑ i, dR (b.repr (x * b i) i) :=
        dR_sum D dR hD hDmap hinj Finset.univ _
    _ = ∑ i, b.repr (D x * b i) i := h12.symm
    _ = Algebra.trace R K (D x) := (htrace (D x)).symm

end GeneralTrace

/-! ## 函数域特化 -/

section FunctionField

variable {F K : Type*} [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

/-- 有理函数域上的导数（Mathlib 无 `RatFunc.derivative`），由 `num/denom` 显式给出：
`(p'q - pq') / q^2`。 -/
noncomputable def ratFuncDerivative (r : F⟮X⟯) : F⟮X⟯ :=
  algebraMap F[X] F⟮X⟯ ((RatFunc.num r).derivative * RatFunc.denom r
      - RatFunc.num r * (RatFunc.denom r).derivative)
    / algebraMap F[X] F⟮X⟯ ((RatFunc.denom r) ^ 2)

/-- 标量塔：`F[X] → F(X) → K` 的复合等于 `F[X] → K`。 -/
private theorem algebraMap_polynomial_ratFunc_apply (p : F[X]) :
    algebraMap F⟮X⟯ K (algebraMap F[X] F⟮X⟯ p) = algebraMap F[X] K p :=
  (IsScalarTower.algebraMap_apply F[X] F⟮X⟯ K p).symm

/-- `D` 在 `F(X) ⊂ K` 上与 `ratFuncDerivative` 相容（商法则）。 -/
theorem ratFuncDerivative_compat
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    (r : F⟮X⟯) :
    D (algebraMap F⟮X⟯ K r) = algebraMap F⟮X⟯ K (ratFuncDerivative r) := by
  classical
  by_cases hr : r = 0
  · subst hr
    have h0 : ratFuncDerivative (0 : F⟮X⟯) = 0 := by
      simp [ratFuncDerivative]
    rw [h0]
    simp [hD.map_zero]
  · have hnum0 : RatFunc.num r ≠ 0 := RatFunc.num_ne_zero hr
    have hden0 : RatFunc.denom r ≠ 0 := RatFunc.denom_ne_zero r
    have hrq : r = algebraMap F[X] F⟮X⟯ (RatFunc.num r)
        / algebraMap F[X] F⟮X⟯ (RatFunc.denom r) := (RatFunc.num_div_denom r).symm
    have hrK : algebraMap F⟮X⟯ K r =
        algebraMap F[X] K (RatFunc.num r) / algebraMap F[X] K (RatFunc.denom r) := by
      conv_lhs => rw [hrq]
      rw [map_div₀, algebraMap_polynomial_ratFunc_apply, algebraMap_polynomial_ratFunc_apply]
    rw [hrK]
    have hx : algebraMap F[X] K (RatFunc.num r) ≠ 0 := by
      intro h
      exact hnum0 (FunctionField.algebraMap_injective F K (by simpa using h))
    have hy : algebraMap F[X] K (RatFunc.denom r) ≠ 0 := by
      intro h
      exact hden0 (FunctionField.algebraMap_injective F K (by simpa using h))
    rw [IsDerivation.map_div D hD hx hy, hDmap, hDmap]
    rw [ratFuncDerivative, map_div₀, algebraMap_polynomial_ratFunc_apply,
      algebraMap_polynomial_ratFunc_apply, map_sub, map_mul, map_mul, map_pow]

/-- **迹–导子交换（函数域）**：`D (Tr x) = Tr (D x)`。 -/
theorem trace_derivative_ratFunc
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    (x : K) :
    ratFuncDerivative (Algebra.trace F⟮X⟯ K x) = Algebra.trace F⟮X⟯ K (D x) :=
  dR_trace_eq_trace_derivation
    (R := F⟮X⟯) (K := K)
    (Module.finBasis F⟮X⟯ K) D ratFuncDerivative hD
    (ratFuncDerivative_compat D hD hDmap)
    (FaithfulSMul.algebraMap_injective F⟮X⟯ K) x

/-- **乘积形式**（局部界直接使用）：
`D (Tr (z * b)) = Tr (D z * b) + Tr (z * D b)`。 -/
theorem trace_derivative_mul
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    (z b : K) :
    ratFuncDerivative (Algebra.trace F⟮X⟯ K (z * b)) =
      Algebra.trace F⟮X⟯ K (D z * b) + Algebra.trace F⟮X⟯ K (z * D b) := by
  rw [trace_derivative_ratFunc D hD hDmap (z * b), hD.map_mul, map_add]

end FunctionField

end

end FormalDerivative
