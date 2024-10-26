import FormalDerivativeSchanuel.AxN2Norm
import FormalDerivativeSchanuel.ConstantField
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# 任意有限 `n`：范数检测行与超越性

把 `n = 2` 的检测行（`AxN2Norm.row_detects_product`）推广到任意有限指标集。

**模型层**（`normOrder_prod_finset`、`sum_mul_normOrder_eq_finrank`、
`row_detects_product_family`）：在 `RatFunc k` 上的有限维扩张 `E` 中，若
`algebraMap X = ∏ i, yᵢ ^ aᵢ`，则整数行 `rᵢ = ord₀ (N yᵢ)` 满足
`∑ aᵢ rᵢ = [E : k(T)] ≠ 0`。这里 `a : ι → ℤ` 是任意整数向量；
每个非零向量都得到自己的检测行，这正是原除子接口要的量词。

**抽象桥**（`rowOf`、`rowOf_algebraMap`、`exists_detecting_row`）：
把模型层的 `algebraMap X` 换成显式给出的超越生成元
`T = e X`（`e : RatFunc k ≃ₐ[k] F`），于是调用者不再需要提供
`hT : algebraMap X = ∏ yᵢ ^ aᵢ`；该表示由 `e` 的选取直接构造。

**乘法独立 ⇒ 超越**（`transcendental_prod_zpow_of_independent`）：
给定 `yᵢ ∈ Kˣ` 模 `C×` 乘法独立，每个非零整数向量 `a` 给出的乘积
`w = ∏ yᵢ ^ aᵢ` 都不在 `C` 中；由 `C = ker D` 得 `D w ≠ 0`，
再用 `transcendental_of_derivation_ne_zero` 得到 `w` 在 `C` 上超越。

还未形式化的两步（不在此文件伪装成已证）：

* 从坐标生成域 `E = C(xᵢ, yᵢ)` 构造超越基、`k` 与 `F = k⟮w⟯`，
  并证明 `E / F` 有限（需要 `IsTranscendenceBasis` 的扩张与
  “有限生成 + 代数 ⇒ 有限维”的接线）；
* 迹/留数消去：需要把 `∂ = d/dT` 延拓到有限可分扩张 `E / F`
  （mathlib 目前缺少导子沿可分扩张的延拓），再证
  `Tr(∂z) = ∂(Tr z)` 与 `Tr(∂z/z) = ∂(N z)/N z`。
-/

set_option maxHeartbeats 1600000
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormalDerivativeSchanuel

namespace AxNormGeneral

open Polynomial
open FormalDerivative
open AxN2Norm

/-! ## 有限族：`RatFunc k` 模型 -/

section RatFuncModel

variable {k : Type*} [Field k]
variable {E : Type*} [Field E] [Algebra (RatFunc k) E] [FiniteDimensional (RatFunc k) E]

/-- 整数行对有限乘积可加。 -/
theorem normOrder_prod_finset {ι : Type*} (s : Finset ι) (y : ι → E)
    (hy : ∀ i ∈ s, y i ≠ 0) (a : ι → ℤ) :
    normOrder (k := k) (∏ i ∈ s, y i ^ a i) =
      ∑ i ∈ s, a i * normOrder (k := k) (y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [normOrder_one]
  | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi,
        normOrder_mul (zpow_ne_zero _ (hy i (Finset.mem_insert_self i s)))
          (Finset.prod_ne_zero_iff.mpr fun j hj =>
            zpow_ne_zero _ (hy j (Finset.mem_insert_of_mem hj))),
        ih (fun j hj => hy j (Finset.mem_insert_of_mem hj)),
        normOrder_zpow (hy i (Finset.mem_insert_self i s))]

/-- **有限族检测**：若 `T = ∏ yᵢ ^ aᵢ` 是模型生成元的表示，则整数行
`rᵢ = ord₀ (N yᵢ)` 读出整数向量 `a`。 -/
theorem sum_mul_normOrder_eq_finrank {ι : Type*} [Fintype ι] {y : ι → E}
    (hy : ∀ i, y i ≠ 0) (a : ι → ℤ)
    (hT : algebraMap (RatFunc k) E (RatFunc.X (K := k)) = ∏ i, y i ^ a i) :
    ∑ i, a i * normOrder (k := k) (y i) = (Module.finrank (RatFunc k) E : ℤ) := by
  rw [← normOrder_prod_finset Finset.univ y (fun i _ => hy i) a, ← hT,
    normOrder_algebraMap_X]

/-- **检测行（任意有限 `n`）**：给定 `T = ∏ yᵢ ^ aᵢ` 的表示，行
`rᵢ = ord₀ (N yᵢ)` 满足 `r · a = [E : k(T)] ≠ 0`。 -/
theorem row_detects_product_family {ι : Type*} [Fintype ι] {y : ι → E}
    (hy : ∀ i, y i ≠ 0) (a : ι → ℤ)
    (hT : algebraMap (RatFunc k) E (RatFunc.X (K := k)) = ∏ i, y i ^ a i) :
    (∑ i, a i * normOrder (k := k) (y i) = (Module.finrank (RatFunc k) E : ℤ)) ∧
      (Module.finrank (RatFunc k) E : ℤ) ≠ 0 :=
  ⟨sum_mul_normOrder_eq_finrank hy a hT,
    by exact_mod_cast (Module.finrank_pos (R := RatFunc k) (M := E)).ne'⟩

end RatFuncModel

/-! ## 抽象桥：超越生成元直接给出检测行 -/

section Bridge

variable {k F E : Type*} [Field k] [Field F] [Field E]
variable [Algebra k F] [Algebra F E] [FiniteDimensional F E]

/-- 由 `e : RatFunc k ≃ₐ[k] F` 与范数复合得到的整数读数
`v(z) = ord₀ (e.symm (N z))`。 -/
noncomputable def rowOf (e : RatFunc k ≃ₐ[k] F) (z : E) : ℤ :=
  ordZero k (e.symm (Algebra.norm F z))

/-- 读数对乘法可加。 -/
theorem rowOf_mul (e : RatFunc k ≃ₐ[k] F) {z w : E} (hz : z ≠ 0) (hw : w ≠ 0) :
    rowOf e (z * w) = rowOf e z + rowOf e w := by
  have hz' : e.symm (Algebra.norm F z) ≠ 0 := by
    rw [← map_zero e.symm]
    exact e.symm.injective.ne (Algebra.norm_ne_zero_iff.mpr hz)
  have hw' : e.symm (Algebra.norm F w) ≠ 0 := by
    rw [← map_zero e.symm]
    exact e.symm.injective.ne (Algebra.norm_ne_zero_iff.mpr hw)
  unfold rowOf
  simp only [map_mul]
  exact ordZero_mul k hz' hw'

/-- 读数在 `1` 处为零。 -/
theorem rowOf_one (e : RatFunc k ≃ₐ[k] F) : rowOf e (1 : E) = 0 := by
  unfold rowOf
  simp only [map_one]
  exact ordZero_one k

/-- 读数在逆处取负。 -/
theorem rowOf_inv (e : RatFunc k ≃ₐ[k] F) {z : E} (hz : z ≠ 0) :
    rowOf e z⁻¹ = -rowOf e z := by
  have h := rowOf_mul e (inv_ne_zero hz) hz
  rw [inv_mul_cancel₀ hz, rowOf_one] at h
  exact eq_neg_of_add_eq_zero_left (by simpa [add_comm] using h.symm)

/-- 读数按整数幂线性变化。 -/
theorem rowOf_zpow (e : RatFunc k ≃ₐ[k] F) {z : E} (hz : z ≠ 0) (n : ℤ) :
    rowOf e (z ^ n) = n * rowOf e z := by
  induction n using Int.induction_on with
  | zero => simp [rowOf_one]
  | succ n ih =>
      rw [zpow_add_one₀ hz (n : ℤ), rowOf_mul e (zpow_ne_zero _ hz) hz, ih]
      ring
  | pred n ih =>
      rw [zpow_sub_one₀ hz (-(n : ℤ)), rowOf_mul e (zpow_ne_zero _ hz) (inv_ne_zero hz),
        ih, rowOf_inv e hz]
      ring

/-- 读数对有限乘积可加。 -/
theorem rowOf_prod_finset (e : RatFunc k ≃ₐ[k] F) {ι : Type*} (s : Finset ι) (y : ι → E)
    (hy : ∀ i ∈ s, y i ≠ 0) (a : ι → ℤ) :
    rowOf e (∏ i ∈ s, y i ^ a i) = ∑ i ∈ s, a i * rowOf e (y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rowOf_one]
  | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi,
        rowOf_mul e (zpow_ne_zero _ (hy i (Finset.mem_insert_self i s)))
          (Finset.prod_ne_zero_iff.mpr fun j hj =>
            zpow_ne_zero _ (hy j (Finset.mem_insert_of_mem hj))),
        ih (fun j hj => hy j (Finset.mem_insert_of_mem hj)),
        rowOf_zpow e (hy i (Finset.mem_insert_self i s))]

/-- 生成元的读数是扩张次数：`N(T) = T ^ [E : k(T)]`，`ord₀ T = 1`。 -/
theorem rowOf_algebraMap (e : RatFunc k ≃ₐ[k] F) {T : F}
    (he : e (RatFunc.X (K := k)) = T) :
    rowOf e (algebraMap F E T) = (Module.finrank F E : ℤ) := by
  have hX : e.symm T = RatFunc.X (K := k) := by
    rw [← he, AlgEquiv.symm_apply_apply]
  unfold rowOf
  rw [Algebra.norm_algebraMap, map_pow, hX]
  exact ordZero_X_pow k (Module.finrank F E)

/-- **检测行的显式形式**：行 `rᵢ = rowOf e (yᵢ)` 满足 `r · a = [E : F] ≠ 0`。 -/
theorem sum_mul_rowOf_eq_finrank (e : RatFunc k ≃ₐ[k] F) {T : F}
    (he : e (RatFunc.X (K := k)) = T)
    {ι : Type*} [Fintype ι] {y : ι → E} (hy : ∀ i, y i ≠ 0) (a : ι → ℤ)
    (hprod : algebraMap F E T = ∏ i, y i ^ a i) :
    (∑ i, a i * rowOf e (y i) = (Module.finrank F E : ℤ)) ∧
      (Module.finrank F E : ℤ) ≠ 0 := by
  refine ⟨?_, by exact_mod_cast (Module.finrank_pos (R := F) (M := E)).ne'⟩
  rw [← rowOf_prod_finset e Finset.univ y (fun i _ => hy i) a, ← hprod]
  exact rowOf_algebraMap e he

/-- **每个整数向量都产生检测行**：给定超越生成元 `T` 的模型 `e`
（`e X = T`）与非零 `yᵢ`，若 `T = ∏ yᵢ ^ aᵢ`，则存在整数行 `r`
使 `r · a = [E : k(T)] ≠ 0`。与模型层的区别是 `hT` 不再是输入：
行由 `e` 与 `T` 直接构造，`hT` 只用于识别乘积。 -/
theorem exists_detecting_row (e : RatFunc k ≃ₐ[k] F) {T : F}
    (he : e (RatFunc.X (K := k)) = T)
    {ι : Type*} [Fintype ι] {y : ι → E} (hy : ∀ i, y i ≠ 0) (a : ι → ℤ)
    (hprod : algebraMap F E T = ∏ i, y i ^ a i) :
    ∃ r : ι → ℤ, (∑ i, a i * r i = (Module.finrank F E : ℤ)) ∧
      (Module.finrank F E : ℤ) ≠ 0 :=
  ⟨fun i => rowOf e (y i), sum_mul_rowOf_eq_finrank e he hy a hprod⟩

end Bridge

/-! ## 乘法独立 ⇒ 每个非零乘积超越 -/

section Independence

variable {K : Type*} [Field K] [CharZero K]
variable (D : K → K) (hD : IsDerivation D)

/-- **乘法检测的超越性一半**：若 `yᵢ` 模 `C×` 乘法独立，则每个非零整数向量
`a` 给出的乘积 `w = ∏ yᵢ ^ aᵢ` 在常数域 `C = ker D` 上超越。 -/
theorem transcendental_prod_zpow_of_independent {ι : Type*} [Fintype ι]
    {y : ι → Kˣ}
    (hind : ∀ a : ι → ℤ,
      (((∏ i, y i ^ a i : Kˣ) : K) ∈ constantSubfield D hD) → a = 0)
    {a : ι → ℤ} (ha : a ≠ 0) :
    Transcendental (constantSubfield D hD) (((∏ i, y i ^ a i : Kˣ) : K)) := by
  apply transcendental_of_derivation_ne_zero hD
  intro hzero
  exact ha (hind a (mem_constantSubfield.mpr hzero))

end Independence

end AxNormGeneral

end FormalDerivativeSchanuel
