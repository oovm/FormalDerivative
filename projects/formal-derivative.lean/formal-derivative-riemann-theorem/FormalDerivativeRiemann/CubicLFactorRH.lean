import FormalDerivativeRiemann.CriticalLineGen

set_option maxHeartbeats 1000000
set_option autoImplicit false

/-!
# 三次 L 因子的临界线装配（逻辑块 S6b）

`d = 4`（`D` 有 4 个互异根）时扭 L 因子的次数 ≤ 3：

`L_χ(u) = 1 + A_1 u + A_2 u² + A_3 u³ = ∏_{i∈Fin 3}(1 − α_i u)`。

本文件把 RH（三个零点都在临界圆）归约为**两条显式输入**：

* 上界 `‖α_i‖ ≤ √q`（Bombieri/Stepanov 型）；
* 首项系数 `‖A_3‖ = q^{3/2}`（Vieta 乘积，等价于 `|∏α_i| = q^{3/2}`）。

结论 `cubicLp_root_normSq_of_prod`：`cubicLp` 的每个复零点 `u` 满足
`‖u‖² = q⁻¹`；`cubicLp_critical_line`：写成 `u = q^{-s}` 时 `Re s = 1/2`。

核心是 `CriticalLineGen.eq_of_prod_eq_pow_of_le`：三个非负实数逐项 ≤ √q
且乘积 ≥ (√q)³ 时每项都等于 √q。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

/-- 三次 L 多项式 `1 + a u + b u² + c u³`。 -/
noncomputable def cubicLp (a b c : ℂ) : ℂ[X] :=
  1 + Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2
    + Polynomial.C c * Polynomial.X ^ 3

/-- `∏_{i∈Fin 3}(1 − α_i u)` 的三次系数是 `−α_0α_1α_2`。 -/
theorem coeff_three_prod_linear (α : Fin 3 → ℂ) :
    ((∏ i : Fin 3, (1 - Polynomial.C (α i) * Polynomial.X)) : ℂ[X]).coeff 3
      = -(α 0 * α 1 * α 2) := by
  have hexp : (∏ i : Fin 3, (1 - Polynomial.C (α i) * Polynomial.X))
      = 1 - Polynomial.C (α 0 + α 1 + α 2) * Polynomial.X
        + Polynomial.C (α 0 * α 1 + α 0 * α 2 + α 1 * α 2) * Polynomial.X ^ 2
        - Polynomial.C (α 0 * α 1 * α 2) * Polynomial.X ^ 3 := by
    rw [Fin.prod_univ_three]
    simp only [Polynomial.C_add, Polynomial.C_mul]
    ring
  rw [hexp]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow]
  norm_num

/-- 因子分解给首项系数：`c = −α_0α_1α_2`。 -/
theorem cubic_coeff_three_of_factor {a b c : ℂ} {α : Fin 3 → ℂ}
    (hfac : cubicLp a b c = ∏ i : Fin 3, (1 - Polynomial.C (α i) * Polynomial.X)) :
    c = -(α 0 * α 1 * α 2) := by
  have h : (cubicLp a b c).coeff 3
      = ((∏ i : Fin 3, (1 - Polynomial.C (α i) * Polynomial.X)) : ℂ[X]).coeff 3 := by
    rw [hfac]
  rw [coeff_three_prod_linear] at h
  rw [show (cubicLp a b c).coeff 3 = c by
    simp only [cubicLp, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C_mul_X_pow]
    norm_num] at h
  exact h

/-- **三次 L 因子 RH 的装配**（乘积形式）：若
`cubicLp a b c = ∏_{i∈Fin 3}(1 − α_i u)`、每个 `‖α_i‖ ≤ √q`、且
`‖α_0‖‖α_1‖‖α_2‖ ≥ (√q)³`，则 `cubicLp` 的每个复零点 `u` 满足 `‖u‖² = q⁻¹`。 -/
theorem cubicLp_root_normSq_of_prod {a b c : ℂ} {q : ℝ} (hq : 0 < q) (α : Fin 3 → ℂ)
    (hfac : cubicLp a b c = ∏ i : Fin 3, (1 - Polynomial.C (α i) * Polynomial.X))
    (hle : ∀ i, ‖α i‖ ≤ Real.sqrt q)
    (hprod : (Real.sqrt q) ^ 3 ≤ ‖α 0‖ * ‖α 1‖ * ‖α 2‖)
    {u : ℂ} (hu : (cubicLp a b c).eval u = 0) :
    ‖u‖ ^ 2 = q⁻¹ := by
  rw [hfac, Polynomial.eval_prod] at hu
  rw [Finset.prod_eq_zero_iff] at hu
  obtain ⟨i, -, hi⟩ := hu
  have hi' : 1 - α i * u = 0 := by simpa using hi
  have hprod' : (Real.sqrt q) ^ Fintype.card (Fin 3) ≤ ∏ i : Fin 3, ‖α i‖ := by
    rw [Fintype.card_fin, Fin.prod_univ_three]
    exact hprod
  have hall : ∀ j : Fin 3, ‖α j‖ = Real.sqrt q :=
    eq_of_prod_eq_pow_of_le (c := fun i : Fin 3 => ‖α i‖) (C := Real.sqrt q)
      (fun i => norm_nonneg _) (Real.sqrt_pos.mpr hq) hle hprod'
  have hne : α i ≠ 0 := by
    intro h0
    rw [h0, zero_mul, sub_zero] at hi'
    exact one_ne_zero hi'
  have hmul : α i * u = 1 := by linear_combination -hi'
  have hu' : u = (α i)⁻¹ := (inv_eq_of_mul_eq_one_right hmul).symm
  rw [hu', norm_inv, hall i, inv_pow, Real.sq_sqrt hq.le]

/-- **三次 L 因子 RH 的装配**（首项系数形式）：把乘积输入写成
`‖A_3‖ = q^{3/2}`（即 `‖c‖ = (√q)³`）。 -/
theorem cubicLp_root_normSq_of_leading {a b c : ℂ} {q : ℝ} (hq : 0 < q) (α : Fin 3 → ℂ)
    (hfac : cubicLp a b c = ∏ i : Fin 3, (1 - Polynomial.C (α i) * Polynomial.X))
    (hle : ∀ i, ‖α i‖ ≤ Real.sqrt q)
    (hlead : ‖c‖ = (Real.sqrt q) ^ 3)
    {u : ℂ} (hu : (cubicLp a b c).eval u = 0) :
    ‖u‖ ^ 2 = q⁻¹ := by
  refine cubicLp_root_normSq_of_prod hq α hfac hle ?_ hu
  rw [← hlead, cubic_coeff_three_of_factor hfac, norm_neg, norm_mul, norm_mul]

/-- **三次 L 因子的临界线**：若 `u = q^{-s}` 是 `cubicLp` 的零点，则 `Re s = 1/2`。 -/
theorem cubicLp_critical_line {a b c : ℂ} {q : ℝ} (hq : 1 < q) (α : Fin 3 → ℂ)
    (hfac : cubicLp a b c = ∏ i : Fin 3, (1 - Polynomial.C (α i) * Polynomial.X))
    (hle : ∀ i, ‖α i‖ ≤ Real.sqrt q)
    (hlead : ‖c‖ = (Real.sqrt q) ^ 3)
    {u s : ℂ} (hu : (cubicLp a b c).eval u = 0) (hs : u = (q : ℂ) ^ (-s)) :
    s.re = 1 / 2 :=
  critical_line_of_root_normSq hq
    (cubicLp_root_normSq_of_leading (by linarith) α hfac hle hlead hu) hs

end FormalDerivativeRiemann
