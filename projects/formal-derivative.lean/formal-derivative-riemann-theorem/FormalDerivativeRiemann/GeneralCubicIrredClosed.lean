import FormalDerivativeRiemann.GeneralCubicBaseChangeTower
import FormalDerivativeRiemann.GeneralCubicZetaGen
import FormalDerivativeRiemann.QuadraticFamily

set_option maxHeartbeats 2000000
set_option autoImplicit false

/-!
# 不可约三次模的 L 多项式闭合与临界线

设 `k` 是奇特征有限域，`f` 是首一不可约三次多项式。本文件把前几块的
结果打包成完整的结构识别：

* `AQ_irred_two`：`A_2 = q`（`A2_eq_card`）；
* `LQirred_eq_poly`：`L(u)=Σ_n AQ (chiResC f) n u^n = 1 + A_1 u + q u²`；
* `ZserGen_eq_Lirred_ratio`：`Z(u)=L(u)/((1-u)(1-q u))`；
* `Lirred_root_normSq`、`Lirred_critical_line`：若 `A_1² ≤ 4q`（尺寸输入），
  则分子零点 `u` 满足 `‖u‖²=q⁻¹`，写 `u=q^{-s}` 时 `Re s=1/2`。

尺寸输入 `A_1² ≤ 4q` 仍是独立关口（整塔 Stepanov/Bombieri）。
-/

namespace FormalDerivativeRiemann

open Polynomial PowerSeries Finset
open scoped BigOperators

section IrredClosed

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

/-- `A_0 = 1`。 -/
theorem AQ_irred_zero (f : k[X]) : AQ (chiResC f) 0 = 1 := AQ_zero_of_cubic f

/-- `A_1 = Σ_x η(f(x))`。 -/
theorem AQ_irred_one (f : k[X]) :
    AQ (chiResC f) 1 = ∑ x : k, etaC k (f.eval x) := AQ_one_of_cubic (f := f)

/-- `A_2 = q`（不可约三次）。 -/
theorem AQ_irred_two (p : ℕ) [Fact p.Prime] [CharP k p] {f : k[X]} (hf : f.Monic)
    (hdeg : f.natDegree = 3) (hirr : Irreducible f) (hk : ringChar k ≠ 2) :
    AQ (chiResC f) 2 = (Fintype.card k : ℂ) := A2_eq_card p hf hdeg hirr hk

/-- `A_n = 0`（`n ≥ 3`）。 -/
theorem AQ_irred_ge_three {f : k[X]} (hf : f.Monic) (hdeg : f.natDegree = 3)
    (hk : ringChar k ≠ 2) (n : ℕ) (hn : 3 ≤ n) : AQ (chiResC f) n = 0 :=
  AQ_eq_zero_of_cubic hf hdeg hk n hn

/-- 不可约三次的 L 级数：`Σ A_n u^n = 1 + A_1 u + q u²`。 -/
theorem LQirred_eq_poly (p : ℕ) [Fact p.Prime] [CharP k p] {f : k[X]} (hf : f.Monic)
    (hdeg : f.natDegree = 3) (hirr : Irreducible f) (hk : ringChar k ≠ 2) (u : ℂ) :
    (∑' n : ℕ, AQ (chiResC f) n * u ^ n)
      = 1 + AQ (chiResC f) 1 * u + (Fintype.card k : ℂ) * u ^ 2 := by
  rw [tsum_eq_sum (s := Finset.range 3) (fun n hn => by
    have h3 : 3 ≤ n := by simpa only [Finset.mem_range, not_lt] using hn
    rw [AQ_irred_ge_three hf hdeg hk n h3, zero_mul])]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, AQ_irred_zero,
    AQ_irred_two p hf hdeg hirr hk, pow_zero, pow_one, pow_two, one_mul, zero_add]

/-- `A_2=q` 时的 `L` 幂级数：`1 + A_1 X + q X²`。 -/
noncomputable def LirredSer (f : k[X]) : ℂ⟦X⟧ :=
  1 + PowerSeries.C (AQ (chiResC f) 1) * PowerSeries.X
    + PowerSeries.C (Fintype.card k : ℂ) * PowerSeries.X ^ 2

/-- `LserGen = LirredSer`（用 `A_2=q`）。 -/
theorem LserGen_eq_LirredSer (p : ℕ) [Fact p.Prime] [CharP k p] {f : k[X]}
    (hf : f.Monic) (hdeg : f.natDegree = 3) (hirr : Irreducible f)
    (hk : ringChar k ≠ 2) : LserGen f = LirredSer f := by
  unfold LserGen LirredSer
  rw [AQ_irred_two p hf hdeg hirr hk]

/-- **不可约三次的 ζ 闭式**：`Z(u)=L(u)/((1-u)(1-qu))`（`A_2=q`）。 -/
theorem ZserGen_eq_Lirred_ratio (p : ℕ) [Fact p.Prime] [CharP k p] {f : k[X]}
    (hf : f.Monic) (hdeg : f.natDegree = 3) (hirr : Irreducible f)
    (hk : ringChar k ≠ 2) :
    ZserGen f = LirredSer f * Gs 1 * Gs (Fintype.card k : ℂ) := by
  rw [ZserGen_eq_ratio f hf hdeg hk, LserGen_eq_LirredSer p hf hdeg hirr hk]

/-- 不可约三次的分子多项式值：`L(u)=1+A_1 u+q u²`。 -/
noncomputable def LirredPoly (f : k[X]) (u : ℂ) : ℂ :=
  1 + AQ (chiResC f) 1 * u + (Fintype.card k : ℂ) * u ^ 2

/-- **判别式界下的分子零点**：`z=A_1∈ℤ` 且 `z²≤4q` 时，
`1+A_1u+qu²` 的零点满足 `‖u‖²=q⁻¹`。 -/
theorem Lirred_root_normSq {f : k[X]} {z : ℤ} (hz : AQ (chiResC f) 1 = (z : ℂ))
    (hbound : (z : ℝ) ^ 2 ≤ 4 * (Fintype.card k : ℝ)) {u : ℂ}
    (hu : LirredPoly f u = 0) : ‖u‖ ^ 2 = (Fintype.card k : ℝ)⁻¹ := by
  have hq : (0 : ℝ) < (Fintype.card k : ℝ) := by exact_mod_cast Fintype.card_pos
  have ha : (-(z : ℝ)) ^ 2 ≤ 4 * (Fintype.card k : ℝ) := by
    rw [neg_sq]; exact hbound
  have hu' : familyL (Fintype.card k : ℝ) (-(z : ℝ)) u = 0 := by
    rw [show familyL (Fintype.card k : ℝ) (-(z : ℝ)) u
        = LirredPoly f u by
      unfold familyL LirredPoly
      rw [hz]
      push_cast
      ring]
    exact hu
  exact familyL_root_normSq hq ha hu'

/-- **临界线**：判别式界下，`u=q^{-s}` 的分子零点满足 `Re s=1/2`。 -/
theorem Lirred_critical_line {f : k[X]} {z : ℤ} (hz : AQ (chiResC f) 1 = (z : ℂ))
    (hbound : (z : ℝ) ^ 2 ≤ 4 * (Fintype.card k : ℝ)) {u s : ℂ}
    (hu : LirredPoly f u = 0) (hs : u = (Fintype.card k : ℂ) ^ (-s)) : s.re = 1 / 2 := by
  have hq : (1 : ℝ) < (Fintype.card k : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have ha : (-(z : ℝ)) ^ 2 ≤ 4 * (Fintype.card k : ℝ) := by
    rw [neg_sq]; exact hbound
  have hu' : familyL (Fintype.card k : ℝ) (-(z : ℝ)) u = 0 := by
    rw [show familyL (Fintype.card k : ℝ) (-(z : ℝ)) u = LirredPoly f u by
      unfold familyL LirredPoly
      rw [hz]
      push_cast
      ring]
    exact hu
  exact familyL_critical_line hq ha hu' hs

end IrredClosed

end FormalDerivativeRiemann
