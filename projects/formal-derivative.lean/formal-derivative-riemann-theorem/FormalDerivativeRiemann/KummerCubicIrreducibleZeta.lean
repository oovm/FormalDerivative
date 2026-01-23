import FormalDerivativeRiemann.KummerCubicIrreducibleNorm
import FormalDerivativeRiemann.KummerThreePointGeneralZeta

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 不可约三次的 zeta 闭式与临界线（逻辑块 S5d-3）

把 S5c-2b 的分子/零点机器从"分裂三次"推广到**任意首一三次 `D`**：

* `quad_factor_of_sum_zero`：`1 + a + b = 0` 时
  `1 + a u + b u² = (1−u)(1+(1+a)u)`；
* `quad_factor_root`：再加 `‖1+a‖=√q`，根只有 `u=1` 与 `‖u‖²=q⁻¹`；
* `LKpolyCubic`：`∏_{φ≠1}(1 + A_1 u + A_2 u²)`，
  `LKpolyCubic_eval_zero_normSq`：非 `u=1` 零点在临界圆；
* `ZKserG_cubic_irreducible_eq_ratio/_eq_poly`：`hvan` 由 S5d-1 提供；
* `zetaFunCubic_zero_RH`、`zetaFunCubic_critical_line`。

分裂情形已有 `KummerCubicSplitZeta`；本块补齐不可约情形。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial PowerSeries Finset MulChar
open scoped BigOperators

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

/-! ## 二次因子的代数与根 -/

/-- `1 + a + b = 0` 时 `1 + a u + b u² = (1−u)(1+(1+a)u)`。 -/
theorem quad_factor_of_sum_zero {a b : ℂ} (hsum : 1 + a + b = 0) :
    (1 + Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2 : ℂ[X])
      = (1 - Polynomial.X) * (1 + Polynomial.C (1 + a) * Polynomial.X) := by
  have hb : b = -(1 + a) := by linear_combination hsum
  rw [hb]
  simp only [Polynomial.C_neg, Polynomial.C_add, Polynomial.C_1]
  ring

/-- **二次因子的根**：`1+a+b=0`、`‖1+a‖=√q` 时根为 `u=1` 或 `‖u‖²=q⁻¹`。 -/
theorem quad_factor_root {a b : ℂ} {q : ℝ} (hq : 0 < q) (hsum : 1 + a + b = 0)
    (hnorm : ‖1 + a‖ = Real.sqrt q) {u : ℂ}
    (hu : (1 + Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2).eval u = 0) :
    u = 1 ∨ ‖u‖ ^ 2 = q⁻¹ := by
  rw [quad_factor_of_sum_zero hsum] at hu
  simp only [eval_mul, eval_sub, eval_one, eval_X, eval_add, eval_C] at hu
  rcases mul_eq_zero.mp hu with h | h
  · left
    linear_combination -h
  · right
    have h1 : (1 + a) * u = -1 := by linear_combination h
    have hA1 : 1 + a ≠ 0 := by
      intro hzero
      rw [hzero, norm_zero] at hnorm
      have hqpos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
      linarith
    have hu_eq : u = -1 / (1 + a) := by
      field_simp [hA1]
      linear_combination h1
    rw [hu_eq, norm_div, norm_neg, norm_one, hnorm, div_pow, one_pow,
      Real.sq_sqrt (le_of_lt hq), one_div]

/-! ## 一般三次的分子多项式 -/

/-- 任意 `D` 的分子：`∏_{φ≠1}(1 + A_1 u + A_2 u²)`。 -/
noncomputable def LKpolyCubic (D : k[X]) : ℂ[X] :=
  ∏ φ ∈ sK (k := k) (m := 3),
    (1 + Polynomial.C (AQ (kummerRes φ.1 D) 1) * Polynomial.X
      + Polynomial.C (AQ (kummerRes φ.1 D) 2) * Polynomial.X ^ 2)

/-- 分子按 `A_0+A_1+A_2=0` 分解为 `∏(1−u)(1+(1+A_1)u)`。 -/
theorem LKpolyCubic_factor {D : k[X]}
    (hsum : ∀ φ ∈ sK (k := k) (m := 3),
      AQ (kummerRes φ.1 D) 0 + AQ (kummerRes φ.1 D) 1
        + AQ (kummerRes φ.1 D) 2 = 0) :
    LKpolyCubic (k := k) D
      = ∏ φ ∈ sK (k := k) (m := 3),
          ((1 - Polynomial.X)
            * (1 + Polynomial.C (1 + AQ (kummerRes φ.1 D) 1) * Polynomial.X)) := by
  classical
  rw [LKpolyCubic]
  refine Finset.prod_congr rfl (fun φ hφ => ?_)
  have h0 : AQ (kummerRes φ.1 D) 0 = 1 := AQ_zero _ (kummerRes_one φ.1 D)
  have h := hsum φ hφ
  rw [h0] at h
  exact quad_factor_of_sum_zero h

/-- **分子零点在临界圆**（非 `u=1`）。 -/
theorem LKpolyCubic_eval_zero_normSq {D : k[X]}
    (hsum : ∀ φ ∈ sK (k := k) (m := 3),
      AQ (kummerRes φ.1 D) 0 + AQ (kummerRes φ.1 D) 1
        + AQ (kummerRes φ.1 D) 2 = 0)
    (hnorm : ∀ φ ∈ sK (k := k) (m := 3),
      ‖1 + AQ (kummerRes φ.1 D) 1‖ = Real.sqrt (Fintype.card k))
    {u : ℂ} (h : (LKpolyCubic (k := k) D).eval u = 0) (hu1 : u ≠ 1) :
    ‖u‖ ^ 2 = (Fintype.card k : ℝ)⁻¹ := by
  classical
  rw [LKpolyCubic, Polynomial.eval_prod] at h
  rw [Finset.prod_eq_zero_iff] at h
  obtain ⟨φ, hφmem, hφ0⟩ := h
  have hq : (0 : ℝ) < (Fintype.card k : ℝ) := by exact_mod_cast Fintype.card_pos
  have h0 : AQ (kummerRes φ.1 D) 0 = 1 := AQ_zero _ (kummerRes_one φ.1 D)
  have hφsum := hsum φ hφmem
  rw [h0] at hφsum
  rcases quad_factor_root hq hφsum (hnorm φ hφmem) hφ0 with h1 | h1
  · exact absurd h1 hu1
  · exact h1

/-! ## 不可约三次的 zeta 闭式 -/

/-- 每个多项式因子与幂级数因子一致。 -/
theorem coe_LKpolyCubic_factor (φ : Xm k 3) (D : k[X]) :
    (((1 : ℂ[X]) + Polynomial.C (AQ (kummerRes φ.1 D) 1) * Polynomial.X
        + Polynomial.C (AQ (kummerRes φ.1 D) 2) * Polynomial.X ^ 2 : ℂ[X]) : ℂ⟦X⟧)
      = LserQuad φ D := by
  simp [LserQuad]

/-- 多项式分子与幂级数分子一致。 -/
theorem coe_LKpolyCubic (D : k[X]) :
    ((LKpolyCubic (k := k) D : ℂ[X]) : ℂ⟦X⟧)
      = LKserQuad (k := k) (m := 3) D := by
  classical
  have h : ∀ t : Finset (Xm k 3),
      ((∏ φ ∈ t, ((1 : ℂ[X]) + Polynomial.C (AQ (kummerRes φ.1 D) 1) * Polynomial.X
          + Polynomial.C (AQ (kummerRes φ.1 D) 2) * Polynomial.X ^ 2) : ℂ[X]) : ℂ⟦X⟧)
        = ∏ φ ∈ t, LserQuad φ D := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, ← ih, ← coe_LKpolyCubic_factor]
      simp
  exact h (sK (k := k) (m := 3))

/-- **不可约三次的 zeta 闭式**（二次 L 闭式，S5d-1 提供 `A_n=0`）。 -/
theorem ZKserG_cubic_irreducible_eq_ratio {p : ℕ} [Fact p.Prime] [CharP k p]
    {D : k[X]} (hD : D.Monic) (hirr : Irreducible D) (hdeg : D.natDegree = 3) :
    ZKserG (k := k) (m := 3) D = ZratQuad (k := k) (m := 3) D := by
  refine ZKserG_eq_ratio_quad _ ?_ (fun φ hφ n hn => ?_)
  · rw [hdeg]
    norm_num
  · rw [sK, Finset.mem_erase] at hφ
    obtain ⟨hne, -⟩ := hφ
    have hφ1 : φ.1 ≠ 1 := fun h1 => hne (Subtype.ext h1)
    have hφ3 : φ.1 ^ 3 = 1 := by simpa [kummerSubgroup] using φ.2
    exact AQ_cubic_irreducible_eq_zero hD hirr hdeg φ.1 hφ1 hφ3 hn

/-- **不可约三次的 zeta 闭式（多项式分子形式）**。 -/
theorem ZKserG_cubic_irreducible_eq_poly {p : ℕ} [Fact p.Prime] [CharP k p]
    {D : k[X]} (hD : D.Monic) (hirr : Irreducible D) (hdeg : D.natDegree = 3) :
    ZKserG (k := k) (m := 3) D
      = ((LKpolyCubic (k := k) D : ℂ[X]) : ℂ⟦X⟧) * geomOne
        * geomGeom (Fintype.card k : ℂ) := by
  rw [ZKserG_cubic_irreducible_eq_ratio hD hirr hdeg, ZratQuad, ← coe_LKpolyCubic]

/-! ## 有理形式与临界线 -/

/-- 三次 zeta 的有理形式（分子 `LKpolyCubic`）。 -/
noncomputable def zetaFunCubic (D : k[X]) (u : ℂ) : ℂ :=
  (LKpolyCubic (k := k) D).eval u / ((1 - u) * (1 - (Fintype.card k : ℂ) * u))

theorem zetaFunCubic_eq_zero_iff {D : k[X]} {u : ℂ} (hu : u ≠ 1)
    (huq : (Fintype.card k : ℂ) * u ≠ 1) :
    zetaFunCubic (k := k) D u = 0 ↔ (LKpolyCubic (k := k) D).eval u = 0 := by
  unfold zetaFunCubic
  have hden : ((1 - u) * (1 - (Fintype.card k : ℂ) * u)) ≠ 0 := by
    refine mul_ne_zero (sub_ne_zero.mpr (Ne.symm hu)) (sub_ne_zero.mpr ?_)
    intro h
    exact huq (by linear_combination -h)
  rw [div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd h hden
  · intro h
    exact Or.inl h

/-- **不可约三次的 ζ 形式 RH**：非极点零点满足 `‖u‖² = q⁻¹`。 -/
theorem zetaFunCubic_zero_RH {p : ℕ} [Fact p.Prime] [CharP k p]
    {D : k[X]} (hD : D.Monic) (hirr : Irreducible D) (hdeg : D.natDegree = 3)
    {u : ℂ} (hu : u ≠ 1) (huq : (Fintype.card k : ℂ) * u ≠ 1)
    (hZ : zetaFunCubic (k := k) D u = 0) :
    ‖u‖ ^ 2 = (Fintype.card k : ℝ)⁻¹ := by
  refine LKpolyCubic_eval_zero_normSq ?_ ?_ ((zetaFunCubic_eq_zero_iff hu huq).mp hZ) hu
  · intro φ hφ
    rw [sK, Finset.mem_erase] at hφ
    obtain ⟨hne, -⟩ := hφ
    have hφ1 : φ.1 ≠ 1 := fun h1 => hne (Subtype.ext h1)
    have hφ3 : φ.1 ^ 3 = 1 := by simpa [kummerSubgroup] using φ.2
    exact AQ_zero_add_one_add_two_cubic_irreducible hD hirr hdeg φ.1 hφ1 hφ3
  · intro φ hφ
    rw [sK, Finset.mem_erase] at hφ
    obtain ⟨hne, -⟩ := hφ
    have hφ1 : φ.1 ≠ 1 := fun h1 => hne (Subtype.ext h1)
    have hφ3 : φ.1 ^ 3 = 1 := by simpa [kummerSubgroup] using φ.2
    exact norm_one_add_AQ_one_cubic_irreducible p hD hirr hdeg φ.1 hφ1 hφ3

/-- **不可约三次的临界线**：`u = q^{-σ}` 为非极点零点 ⇒ `Re σ = 1/2`。 -/
theorem zetaFunCubic_critical_line {p : ℕ} [Fact p.Prime] [CharP k p]
    {D : k[X]} (hD : D.Monic) (hirr : Irreducible D) (hdeg : D.natDegree = 3)
    {u σ : ℂ} (hu : u ≠ 1) (huq : (Fintype.card k : ℂ) * u ≠ 1)
    (hZ : zetaFunCubic (k := k) D u = 0) (hsig : u = (Fintype.card k : ℂ) ^ (-σ)) :
    σ.re = 1 / 2 :=
  critical_line_of_root_normSq (by exact_mod_cast Fintype.one_lt_card)
    (zetaFunCubic_zero_RH hD hirr hdeg hu huq hZ) hsig

end Kummer
end FormalDerivativeRiemann
