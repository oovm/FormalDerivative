import FormalDerivative.Algebra.FunctionFieldMason
import FormalDerivative.Algebra.Differentiation

/-!
# Wronskian 的清分母恒等式与局部界的支撑归约

Mason–Stothers 的导子化证明对**有理函数** `a = A/D`、`c = C/D`（公共分母 `D`）使用
Wronskian

`W(a, c) = c·Da − a·Dc`

（`D` 为任意导子）。本文件证明两个与具体域无关的恒等式：

1. **清分母**：`W(A/D, C/D) = W(A, C) / D²`。因此有理函数情形的局部界归结为
   多项式分子 `A, C` 的局部界，公共分母只贡献 `−2·ord_P(D)`，与 `max/min` 的整体平移相消。
2. **支撑归约**：装配定理的逐位置局部界只需在有限个位置的支撑并集上验证；
   在支撑之外三项系数同时为零，不等式退化为 `0 ≥ 0`。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors
open Polynomial FunctionField

section Wronskian

variable {L : Type*} [Field L]

/-- 导子的商法则（由 Leibniz 律推出）：`d (x⁻¹) = −D x · (x²)⁻¹`。 -/
theorem IsDerivation.map_inv' (d : L → L) (hd : IsDerivation d) {x : L} (hx : x ≠ 0) :
    d x⁻¹ = -(d x) * (x ^ 2)⁻¹ := by
  have h1 : d x * x⁻¹ + x * d x⁻¹ = 0 := by
    have h := hd.map_mul x x⁻¹
    rw [mul_inv_cancel₀ hx, hd.map_one] at h
    exact h.symm
  have h2 : x * d x⁻¹ = -(d x * x⁻¹) := by linear_combination h1
  have h3 : d x⁻¹ = (x * d x⁻¹) * x⁻¹ := by
    field_simp
  rw [h3, h2]
  field_simp

/-- **Wronskian 的清分母恒等式**：`W(A/D, C/D) = W(A, C) / D²`。 -/
theorem wronskian_div_div (d : L → L) (hd : IsDerivation d) {A C D : L} (hD : D ≠ 0) :
    (C / D) * d (A / D) - (A / D) * d (C / D) = (C * d A - A * d C) / D ^ 2 := by
  have hA : d (A / D) = (d A * D - A * d D) / D ^ 2 := by
    rw [div_eq_mul_inv, hd.map_mul, IsDerivation.map_inv' d hd hD]
    field_simp
    ring
  have hC : d (C / D) = (d C * D - C * d D) / D ^ 2 := by
    rw [div_eq_mul_inv, hd.map_mul, IsDerivation.map_inv' d hd hD]
    field_simp
    ring
  rw [hA, hC]
  field_simp
  ring

/-- 加性关系下的 Wronskian 三种配对一致（含导子版本）。 -/
theorem wronskian_three_pairings (d : L → L) (hd : IsDerivation d) {a b c : L}
    (h : a + b = c) :
    c * d a - a * d c = d a * b - a * d b ∧
      c * d a - a * d c = b * d c - d b * c := by
  constructor
  · rw [← h, hd.map_add]; ring
  · rw [← h, hd.map_add]; ring

end Wronskian

section Support

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

/-- 局部界的支撑集合：`E`、`div W` 与 `div a, div b, div c` 的支撑并集。 -/
noncomputable def localBoundSupport (E : Place F K →₀ ℤ) (a b c W : K) :
    Finset (Place F K) := by
  classical
  exact E.support ∪ (trueDivisorFinsupp F K W).support ∪ (trueDivisorFinsupp F K a).support ∪
    (trueDivisorFinsupp F K b).support ∪ (trueDivisorFinsupp F K c).support

/-- **局部界的支撑归约**：只需在 `localBoundSupport` 上验证逐位置不等式。 -/
theorem localBound_of_support (E : Place F K →₀ ℤ) {a b c W : K}
    (h : ∀ P ∈ localBoundSupport F K E a b c W,
      E P + trueDivisorFinsupp F K W P ≥ localBoundDivisor F K a b c P) :
    ∀ P : Place F K,
      E P + trueDivisorFinsupp F K W P ≥ localBoundDivisor F K a b c P := by
  classical
  intro P
  by_cases hP : P ∈ localBoundSupport F K E a b c W
  · exact h P hP
  · -- 支撑之外：五个系数全为零
    have hE : E P = 0 := by
      by_contra hne
      exact hP (by
        simp only [localBoundSupport, Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Finsupp.mem_support_iff.mpr hne)))))
    have hW : trueDivisorFinsupp F K W P = 0 := by
      by_contra hne
      exact hP (by
        simp only [localBoundSupport, Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl (Or.inr (Finsupp.mem_support_iff.mpr hne)))))
    have ha : trueDivisorFinsupp F K a P = 0 := by
      by_contra hne
      exact hP (by
        simp only [localBoundSupport, Finset.mem_union]
        exact Or.inl (Or.inl (Or.inr (Finsupp.mem_support_iff.mpr hne))))
    have hb : trueDivisorFinsupp F K b P = 0 := by
      by_contra hne
      exact hP (by
        simp only [localBoundSupport, Finset.mem_union]
        exact Or.inl (Or.inr (Finsupp.mem_support_iff.mpr hne)))
    have hc : trueDivisorFinsupp F K c P = 0 := by
      by_contra hne
      exact hP (by
        simp only [localBoundSupport, Finset.mem_union]
        exact Or.inr (Finsupp.mem_support_iff.mpr hne))
    rw [hE, hW]
    -- 三项系数为零：`max = min = 0`，离散度为零，根基为零
    have hsp : divisorSpread F K (trueDivisorFinsupp F K a) (trueDivisorFinsupp F K b)
        (trueDivisorFinsupp F K c) P = 0 := by
      rw [divisorSpread_apply, ha, hb, hc]
      simp
    have hrad : divisorRadical F K (divisorSpread F K (trueDivisorFinsupp F K a)
        (trueDivisorFinsupp F K b) (trueDivisorFinsupp F K c)) P = 0 := by
      rw [divisorRadical_apply, hsp, if_pos rfl]
    simp only [localBoundDivisor, Finsupp.add_apply, Finsupp.neg_apply, divisorMax_apply,
      divisorMin_apply, ha, hb, hc, hrad]
    norm_num

end Support

end FormalDerivative
