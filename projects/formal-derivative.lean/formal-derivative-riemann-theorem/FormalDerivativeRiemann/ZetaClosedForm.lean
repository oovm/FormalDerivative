import FormalDerivativeRiemann.HasseWeilGen
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse

set_option maxHeartbeats 4000000
set_option autoImplicit false

/-!
# ζ 函数闭式：`Z = L/((1−u)(1−qu))` 与点数对数导数

Riemann 假设在函数域上的标准陈述针对 **ζ 函数**

`Z(u) = exp(Σ_{r≥1} N_r u^r / r)`，`N_r = #E(F_{q^r})`。

本文件证明其闭式与对数导数恒等式（不引入 `exp/log`，直接用幂级数）：

* `geomOne = Σ u^n = (1−u)⁻¹`、`geomGeom q = Σ q^n u^n = (1−qu)⁻¹`；
* `zetaSeries D d = L_D(u)·geomOne·geomGeom q`，即 `Z = L/((1−u)(1−qu))`；
* `zeta_deriv_pointCount`：**`u·Z′(u) = Z(u)·Σ_{r≥1} N_r u^r`**，
  其中 `N_r = q^r + 1 + B_r` 正是射影点数（块 A 的 `BQ` 读数 +
  `HasseWeilGen.hasseWeil_projective_gen`）；
* `zeta_zero_RH`、`zeta_critical_line`：`Z(u) = 0`（`u` 非极点）
  ⇒ `‖u‖² = q⁻¹`、`Re s = 1/2`。

这补上了蓝图“ζ 闭式 `Z=L/((1-u)(1-qu))` 与临界线合并成最终 RH 陈述”一项。
-/

namespace FormalDerivativeRiemann

open Polynomial PowerSeries Finset
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {p m : ℕ} [Fact p.Prime] [CharP F p]

/-! ## 两个几何级数 -/

/-- `Σ u^n`。 -/
noncomputable abbrev geomOne : ℂ⟦X⟧ := PowerSeries.mk fun _ : ℕ => 1

/-- `Σ q^n u^n`。 -/
noncomputable abbrev geomGeom (c : ℂ) : ℂ⟦X⟧ := PowerSeries.mk fun n : ℕ => c ^ n

theorem geomOne_eq_inv : geomOne = (1 - PowerSeries.X : ℂ⟦X⟧)⁻¹ := by
  have hc : PowerSeries.constantCoeff (1 - PowerSeries.X : ℂ⟦X⟧) ≠ 0 := by
    simp
  rw [PowerSeries.eq_inv_iff_mul_eq_one hc]
  ext n
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_mk]
  rcases n with _ | k
  · simp
  · rw [show PowerSeries.coeff (k + 1) (geomOne * PowerSeries.X) = 1 from by
        rw [mul_comm, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]]
    simp

theorem geomGeom_eq_inv (c : ℂ) :
    geomGeom c = (1 - PowerSeries.C c * PowerSeries.X : ℂ⟦X⟧)⁻¹ := by
  have hc : PowerSeries.constantCoeff (1 - PowerSeries.C c * PowerSeries.X : ℂ⟦X⟧) ≠ 0 := by
    rw [map_sub, PowerSeries.constantCoeff_one, map_mul, PowerSeries.constantCoeff_C,
      PowerSeries.constantCoeff_X, mul_zero, sub_zero]
    exact one_ne_zero
  rw [PowerSeries.eq_inv_iff_mul_eq_one hc]
  ext n
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_mk]
  rcases n with _ | k
  · simp
  · have h2 : PowerSeries.coeff (k + 1) (geomGeom c * (PowerSeries.C c * PowerSeries.X))
        = c ^ (k + 1) := by
      rw [show geomGeom c * (PowerSeries.C c * PowerSeries.X)
          = PowerSeries.X * (geomGeom c * PowerSeries.C c) from by ring,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul_C, PowerSeries.coeff_mk, pow_succ]
    rw [h2]
    simp

theorem deriv_geomOne : (d⁄dX geomOne : ℂ⟦X⟧) = geomOne * geomOne := by
  rw [geomOne_eq_inv, PowerSeries.derivative_inv']
  have hd : (d⁄dX (1 - PowerSeries.X : ℂ⟦X⟧)) = -1 := by
    rw [Derivation.map_sub, PowerSeries.derivative_one, PowerSeries.derivative_X]
    ring
  rw [hd]
  ring

theorem deriv_geomGeom (c : ℂ) :
    (d⁄dX (geomGeom c) : ℂ⟦X⟧) = PowerSeries.C c * (geomGeom c * geomGeom c) := by
  rw [geomGeom_eq_inv, PowerSeries.derivative_inv']
  have hd : (d⁄dX (1 - PowerSeries.C c * PowerSeries.X : ℂ⟦X⟧)) = -PowerSeries.C c := by
    rw [Derivation.map_sub, PowerSeries.derivative_one, PowerSeries.derivative_C_mul_X]
    ring
  rw [hd]
  ring

/-! ## ζ 级数与对数导数恒等式 -/

/-- `Z(u) = L_D(u)/((1−u)(1−qu))`（幂级数形式）。 -/
noncomputable abbrev zetaSeries (D : F[X]) (d : ℕ) : ℂ⟦X⟧ :=
  Lser D d * geomOne * geomGeom (Fintype.card F : ℂ)

/-- `u·Z′ = Z·(u·Σ B_j u^{j-1} + u/(1−u) + qu/(1−qu))`。 -/
theorem zeta_deriv {D : F[X]} {d : ℕ} (hp2 : p ≠ 2) (hD : D.Monic) (hd : D.natDegree = d)
    (hod : Odd d) :
    PowerSeries.X * (d⁄dX (zetaSeries D d))
      = zetaSeries D d * (PowerSeries.X * Bser D + PowerSeries.X * geomOne
          + PowerSeries.C (Fintype.card F : ℂ) * PowerSeries.X * geomGeom (Fintype.card F : ℂ)) := by
  have hL : Lser D d * Bser D = d⁄dX (Lser D d) := Lser_mul_Bser hp2 hD hd hod
  have hd1 : (d⁄dX (Lser D d * geomOne * geomGeom (Fintype.card F : ℂ)) : ℂ⟦X⟧)
      = (d⁄dX (Lser D d)) * geomOne * geomGeom (Fintype.card F : ℂ)
        + Lser D d * (geomOne * geomOne) * geomGeom (Fintype.card F : ℂ)
        + Lser D d * geomOne
            * (PowerSeries.C (Fintype.card F : ℂ)
              * (geomGeom (Fintype.card F : ℂ) * geomGeom (Fintype.card F : ℂ))) := by
    rw [Derivation.leibniz, Derivation.leibniz, deriv_geomOne, deriv_geomGeom]
    simp only [smul_eq_mul]
    ring
  rw [zetaSeries, hd1, ← hL]
  ring

/-- **点数对数导数**：`u·Z′(u) = Z(u)·Σ_{r≥1} N_r u^r`，`N_r = q^r + 1 + B_r`。 -/
theorem zeta_deriv_pointCount {D : F[X]} {d : ℕ} (hp2 : p ≠ 2) (hD : D.Monic)
    (hd : D.natDegree = d) (hod : Odd d) :
    PowerSeries.X * (d⁄dX (zetaSeries D d))
      = zetaSeries D d * PowerSeries.mk (fun r : ℕ =>
          if r = 0 then 0 else ((Fintype.card F : ℂ) ^ r + 1 + BQ (chiResC D) r)) := by
  have hX : (PowerSeries.X * Bser D + PowerSeries.X * geomOne
      + PowerSeries.C (Fintype.card F : ℂ) * PowerSeries.X * geomGeom (Fintype.card F : ℂ))
      = PowerSeries.mk (fun r : ℕ =>
          if r = 0 then 0 else ((Fintype.card F : ℂ) ^ r + 1 + BQ (chiResC D) r)) := by
    ext r
    rcases r with _ | k
    · rw [map_add, map_add]
      have h1 : PowerSeries.coeff 0 (PowerSeries.X * Bser D) = 0 := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
        simp
      have h2 : PowerSeries.coeff 0 (PowerSeries.X * geomOne) = 0 := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
        simp
      have h3 : PowerSeries.coeff 0
          (PowerSeries.C (Fintype.card F : ℂ) * PowerSeries.X * geomGeom (Fintype.card F : ℂ))
          = 0 := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
        simp
      rw [h1, h2, h3]
      simp
    · have h1 : PowerSeries.coeff (k + 1) (PowerSeries.X * Bser D) = BQ (chiResC D) (k + 1) := by
        rw [PowerSeries.coeff_succ_X_mul, Bser, PowerSeries.coeff_mk]
      have h2 : PowerSeries.coeff (k + 1) (PowerSeries.X * geomOne) = 1 := by
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
      have h3 : PowerSeries.coeff (k + 1)
          (PowerSeries.C (Fintype.card F : ℂ) * PowerSeries.X * geomGeom (Fintype.card F : ℂ))
          = (Fintype.card F : ℂ) ^ (k + 1) := by
        rw [show PowerSeries.C (Fintype.card F : ℂ) * PowerSeries.X
              * geomGeom (Fintype.card F : ℂ)
            = PowerSeries.C (Fintype.card F : ℂ)
              * (PowerSeries.X * geomGeom (Fintype.card F : ℂ)) from by ring,
          PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, pow_succ]
        ring
      rw [map_add, map_add, h1, h2, h3, PowerSeries.coeff_mk]
      simp
      ring
  rw [zeta_deriv hp2 hD hd hod, hX]

/-! ## ζ 零点与临界线 -/

/-- ζ 函数（作为有理函数）在 `u` 处的值。 -/
noncomputable def zetaFun (D : F[X]) (d : ℕ) (u : ℂ) : ℂ :=
  (LPoly D d).eval u / ((1 - u) * (1 - (Fintype.card F : ℂ) * u))

theorem zetaFun_eq_zero_iff {D : F[X]} {d : ℕ} {u : ℂ}
    (hu : u ≠ 1) (huq : (Fintype.card F : ℂ) * u ≠ 1) :
    zetaFun D d u = 0 ↔ (LPoly D d).eval u = 0 := by
  unfold zetaFun
  have hden : ((1 - u) * (1 - (Fintype.card F : ℂ) * u)) ≠ 0 := by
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

/-- **ζ 函数形式的 Riemann 假设**：`Z(u) = 0`（`u` 不是极点）⇒ `‖u‖² = q⁻¹`。 -/
theorem zeta_zero_RH {D : F[X]} {d g : ℕ} (hp2 : p ≠ 2) (hD : D.Monic)
    (hd : D.natDegree = d) (hdg : d = 2 * g + 1) (hg : 1 ≤ g) (hsf : Squarefree D)
    {u : ℂ} (hu : u ≠ 1) (huq : (Fintype.card F : ℂ) * u ≠ 1)
    (hZ : zetaFun D d u = 0) :
    ‖u‖ ^ 2 = (Fintype.card F : ℝ)⁻¹ :=
  normSq_LPoly_root_general hp2 hD hd hdg hg hsf ((zetaFun_eq_zero_iff hu huq).mp hZ)

/-- **ζ 函数形式的临界线**：`u = q^{-s}` 是 `Z` 的零点（非极点）⇒ `Re s = 1/2`。 -/
theorem zeta_critical_line {D : F[X]} {d g : ℕ} (hp2 : p ≠ 2) (hD : D.Monic)
    (hd : D.natDegree = d) (hdg : d = 2 * g + 1) (hg : 1 ≤ g) (hsf : Squarefree D)
    {u s : ℂ} (hu : u ≠ 1) (huq : (Fintype.card F : ℂ) * u ≠ 1)
    (hZ : zetaFun D d u = 0) (hs : u = (Fintype.card F : ℂ) ^ (-s)) :
    s.re = 1 / 2 :=
  LPoly_critical_line_general hp2 hD hd hdg hg hsf
    ((zetaFun_eq_zero_iff hu huq).mp hZ) hs

end FormalDerivativeRiemann



