import FormalDerivative.Algebra.FunctionFieldDivisor

/-!
# Riemann–Roch 空间

设 `K / F` 是函数域，`D` 是完整位置集 `Place F K` 上的除子（有限支撑整系数函数）。
本文件定义 Riemann–Roch 空间

`L(D) = { f ∈ K | f = 0 或 ∀ P, ord_P f + D P ≥ 0 }`，

并给出对 `Submodule F K` 结构所需的封闭性：零元、加法、`F`-数乘。

## 约定

`placeOrderFull` 在 `x = 0` 处取约定值 `0`（junk 值），因此定义中把 `f = 0`
单独放进析取式；对 `f ≠ 0` 的条件用 `mem_riemannRochSpace_iff` 展开。

## 关于 `fullDivisorDegree` 与主除子次数

`fullDivisorDegree` 把两个图表整个并起来计数，`X = 0` 与 `X = ∞` 之外的每个位置
在两个图表中各被计一次，因此**完整主除子的次数一般不为零**（见
`fullPrincipalDivisorFinsupp_apply_placeOrderFull` 与
`fullDivisorDegree_add_fullPrincipalDivisorDegree_nonneg_of_mem`：
`f ∈ L(D)` 只给出 `deg D + deg (div f) ≥ 0`）。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors
open Polynomial FunctionField

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

noncomputable section

set_option maxHeartbeats 800000

/-! ## 完整位置阶的基本性质 -/

@[simp]
theorem placeOrderFull_zero (P : Place F K) : placeOrderFull F K P (0 : K) = 0 := by
  rcases P with P | P
  · exact placeOrder_zero F K P
  · exact infinityOrder_zero F K P

@[simp]
theorem placeOrderFull_one (P : Place F K) : placeOrderFull F K P (1 : K) = 0 := by
  rcases P with P | P
  · exact placeOrder_one F K P
  · exact infinityOrder_one F K P

/-- 完整位置的阶对乘法可加（两个因子都非零）。 -/
theorem placeOrderFull_mul (P : Place F K) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    placeOrderFull F K P (x * y) = placeOrderFull F K P x + placeOrderFull F K P y := by
  rcases P with P | P
  · exact placeOrder_mul F K P hx hy
  · exact infinityOrder_mul F K P hx hy

/-- 有限位置处非零常数（`F` 的像）的阶为零。 -/
theorem placeOrder_algebraMap_const (P : FinitePlace F K) {c : F} (hc : c ≠ 0) :
    placeOrder F K P (algebraMap F K c) = 0 := by
  have hFFXK : IsScalarTower F F[X] K := by
    refine IsScalarTower.of_algebraMap_eq fun c => ?_
    rw [IsScalarTower.algebraMap_apply F F⟮X⟯ K c,
        IsScalarTower.algebraMap_apply F[X] F⟮X⟯ K (algebraMap F F[X] c),
        IsScalarTower.algebraMap_apply F F[X] F⟮X⟯ c]
  have hFBK : IsScalarTower F (ringOfIntegers F K) K := by
    refine IsScalarTower.of_algebraMap_eq fun c => ?_
    rw [show algebraMap F (ringOfIntegers F K) c =
        algebraMap F[X] (ringOfIntegers F K) (algebraMap F F[X] c) from rfl,
      ← IsScalarTower.algebraMap_apply F[X] (ringOfIntegers F K) K (algebraMap F F[X] c),
      ← IsScalarTower.algebraMap_apply F F[X] K c]
  rw [IsScalarTower.algebraMap_apply F (ringOfIntegers F K) K c]
  exact placeOrder_of_isUnit F K P
    (IsUnit.map (algebraMap F (ringOfIntegers F K)) (isUnit_iff_ne_zero.mpr hc))

/-- 无穷远位置处非零常数（`F` 的像）的阶为零。 -/
theorem infinityOrder_algebraMap_const (P : InfinityPlace F K) {c : F} (hc : c ≠ 0) :
    infinityOrder F K P (algebraMap F K c) = 0 := by
  have hFAK : IsScalarTower F ↥(infinityPolynomials F K) K :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hFBK : IsScalarTower F (InfinityIntegers F K) K := by
    refine IsScalarTower.of_algebraMap_eq fun c => ?_
    rw [show algebraMap F (InfinityIntegers F K) c =
        algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K)
          (algebraMap F ↥(infinityPolynomials F K) c) from rfl,
      ← IsScalarTower.algebraMap_apply ↥(infinityPolynomials F K) (InfinityIntegers F K) K
        (algebraMap F ↥(infinityPolynomials F K) c),
      ← IsScalarTower.algebraMap_apply F ↥(infinityPolynomials F K) K c]
  rw [IsScalarTower.algebraMap_apply F (InfinityIntegers F K) K c]
  exact infinityOrder_of_isUnit F K P
    (IsUnit.map (algebraMap F (InfinityIntegers F K)) (isUnit_iff_ne_zero.mpr hc))

/-- 完整位置处非零常数的阶为零。 -/
theorem placeOrderFull_algebraMap_const (P : Place F K) {c : F} (hc : c ≠ 0) :
    placeOrderFull F K P (algebraMap F K c) = 0 := by
  rcases P with P | P
  · exact placeOrder_algebraMap_const F K P hc
  · exact infinityOrder_algebraMap_const F K P hc

/-! ## 除子次数的非负性 -/

omit [IsScalarTower F[X] F⟮X⟯ K] [FiniteDimensional F⟮X⟯ K]
  [Algebra.IsSeparable F⟮X⟯ K] [IsScalarTower F F⟮X⟯ K] in
/-- 逐点非负的除子其次数非负。 -/
theorem fullDivisorDegree_nonneg {D : Place F K →₀ ℤ} (h : ∀ P, 0 ≤ D P) :
    0 ≤ fullDivisorDegree F K D := by
  rw [fullDivisorDegree]
  refine Finsupp.sum_nonneg ?_
  intro P _
  exact mul_nonneg (h P) (by positivity)

/-! ## Riemann–Roch 空间 -/

/-- Riemann–Roch 空间 `L(D)`：在 `D` 的每个位置处极点阶不超过 `D P` 的元素。

`f = 0` 单独处理，因为 `placeOrderFull` 在 `0` 处取约定值 `0`，不满足一般的
“阶 + 系数 ≥ 0”语义。 -/
def riemannRochSpace (D : Place F K →₀ ℤ) : Submodule F K where
  carrier := {f : K | f = 0 ∨ ∀ P, (0 : ℤ) ≤ D P + placeOrderFull F K P f}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro f g hf hg
    change f + g = 0 ∨ ∀ P, (0 : ℤ) ≤ D P + placeOrderFull F K P (f + g)
    have hf' : f = 0 ∨ ∀ P, (0 : ℤ) ≤ D P + placeOrderFull F K P f := hf
    have hg' : g = 0 ∨ ∀ P, (0 : ℤ) ≤ D P + placeOrderFull F K P g := hg
    rcases hf' with rfl | hf
    · simpa only [zero_add] using hg'
    rcases hg' with rfl | hg
    · simpa only [add_zero] using (Or.inr hf)
    by_cases hfg : f + g = 0
    · exact Or.inl hfg
    · refine Or.inr fun P => ?_
      have hmin := placeOrderFull_add_ge_min F K P (x := f) (y := g) hfg
      have hfP : 0 ≤ D P + placeOrderFull F K P f := hf P
      have hgP : 0 ≤ D P + placeOrderFull F K P g := hg P
      have hle : D P + min (placeOrderFull F K P f) (placeOrderFull F K P g) ≤
          D P + placeOrderFull F K P (f + g) := by linarith
      have hnonneg : 0 ≤ D P + min (placeOrderFull F K P f) (placeOrderFull F K P g) := by
        rcases le_total (placeOrderFull F K P f) (placeOrderFull F K P g) with h | h
        · rw [min_eq_left h]; exact hfP
        · rw [min_eq_right h]; exact hgP
      linarith
  smul_mem' := by
    intro c f hf
    rw [Algebra.smul_def]
    change (algebraMap F K c) * f = 0 ∨
      ∀ P, (0 : ℤ) ≤ D P + placeOrderFull F K P ((algebraMap F K c) * f)
    by_cases hc : c = 0
    · left
      rw [hc, map_zero, zero_mul]
    by_cases hf0 : f = 0
    · left
      rw [hf0, mul_zero]
    · have hcK : algebraMap F K c ≠ 0 :=
        (IsUnit.map (algebraMap F K) (isUnit_iff_ne_zero.mpr hc)).ne_zero
      refine Or.inr fun P => ?_
      rw [placeOrderFull_mul F K P hcK hf0, placeOrderFull_algebraMap_const F K P hc, zero_add]
      rcases hf with h | h
      · exact absurd h hf0
      · exact h P

/-- `f ≠ 0` 时 Riemann–Roch 空间的去 junk 形式。 -/
theorem mem_riemannRochSpace_iff {D : Place F K →₀ ℤ} {f : K} (hf : f ≠ 0) :
    f ∈ riemannRochSpace F K D ↔ ∀ P, (0 : ℤ) ≤ D P + placeOrderFull F K P f := by
  change f = 0 ∨ (∀ P, (0 : ℤ) ≤ D P + placeOrderFull F K P f) ↔ _
  constructor
  · rintro (h | h)
    · exact absurd h hf
    · exact h
  · exact Or.inr

/-- Riemann–Roch 空间对除子的逐点序单调。 -/
theorem riemannRochSpace_mono {D D' : Place F K →₀ ℤ} (h : ∀ P, D P ≤ D' P) :
    riemannRochSpace F K D ≤ riemannRochSpace F K D' := by
  intro f hf
  change f = 0 ∨ ∀ P, (0 : ℤ) ≤ D' P + placeOrderFull F K P f
  rcases hf with rfl | hf
  · exact Or.inl rfl
  · refine Or.inr fun P => ?_
    linarith [h P, hf P]

/-! ## 常数与 `L(0)` -/

/-- `1 ∈ L(D)` 当且仅当 `D` 逐点非负。 -/
theorem one_mem_riemannRochSpace_iff {D : Place F K →₀ ℤ} :
    (1 : K) ∈ riemannRochSpace F K D ↔ ∀ P, (0 : ℤ) ≤ D P := by
  rw [mem_riemannRochSpace_iff F K (D := D) one_ne_zero]
  simp

/-- 单位元素属于 `L(0)`。 -/
theorem one_mem_riemannRochSpace_zero : (1 : K) ∈ riemannRochSpace F K 0 :=
  (one_mem_riemannRochSpace_iff F K).mpr fun _ => le_refl 0

/-- 常数属于 `L(0)`。 -/
theorem algebraMap_mem_riemannRochSpace_zero (c : F) :
    algebraMap F K c ∈ riemannRochSpace F K 0 := by
  have h : c • (1 : K) ∈ riemannRochSpace F K 0 :=
    (riemannRochSpace F K 0).smul_mem c (one_mem_riemannRochSpace_zero F K)
  simpa [Algebra.smul_def] using h

/-! ## 主除子的完整系数

`f ≠ 0` 时，完整主除子在每个位置的系数就是该位置的阶。 -/

/-- 非零元素的完整主除子系数等于完整位置阶。 -/
theorem fullPrincipalDivisorFinsupp_apply_placeOrderFull {x : K} (hx : x ≠ 0)
    (P : Place F K) :
    fullPrincipalDivisorFinsupp F K x P = placeOrderFull F K P x := by
  rcases P with P | P
  · rw [fullPrincipalDivisorFinsupp_inl, principalDivisor_eq_placeOrder F K P hx]
    exact (placeOrderFull_inl F K P x).symm
  · rw [fullPrincipalDivisorFinsupp_inr, infinityPrincipalDivisor_eq_infinityOrder F K P hx]
    exact (placeOrderFull_inr F K P x).symm

/-- `f ∈ L(D)` 时 `D + div f` 逐点非负，从而次数非负。

这是“主除子次数为零 ⇒ `L(D) = ⊥`（当 `deg D < 0`）”论证中实际可用的部分：
完整主除子的次数一般不为零，所以这里只能得到
`deg D + deg (div f) ≥ 0`。 -/
theorem fullDivisorDegree_add_fullPrincipalDivisorDegree_nonneg_of_mem
    {D : Place F K →₀ ℤ} {f : K} (hf0 : f ≠ 0)
    (hf : f ∈ riemannRochSpace F K D) :
    0 ≤ fullDivisorDegree F K D +
      fullDivisorDegree F K (fullPrincipalDivisorFinsupp F K f) := by
  have hmem : ∀ P, 0 ≤ (D + fullPrincipalDivisorFinsupp F K f) P := by
    intro P
    rw [Finsupp.add_apply, fullPrincipalDivisorFinsupp_apply_placeOrderFull F K hf0 P]
    exact (mem_riemannRochSpace_iff F K (D := D) hf0).mp hf P
  rw [← fullDivisorDegree_add]
  exact fullDivisorDegree_nonneg F K hmem

end

end FormalDerivative

