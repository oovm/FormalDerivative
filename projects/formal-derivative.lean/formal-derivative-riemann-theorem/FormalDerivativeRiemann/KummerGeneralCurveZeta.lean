import FormalDerivativeRiemann.KummerGeneralLeading

set_option maxHeartbeats 5000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 一般 Kummer 参数 ζ 的真实曲线点数解释（逻辑块 S94）

`ZKserG` 的指数级数由 `NKG_r=q^r+1+Σφ BQ_r(φ)` 定义。
`NaffK_eq_NKG` 证明在 `m∣q−1` 时，第 `r` 层仿射点数正是 `NKG_r−1`。
因此 `NKG_r` 就是“仿射点加唯一无穷远点”的点数。

本块用对数导数 ODE 证明：若再乘 `(1−u)⁻¹` 记录仿射指数级数中未计入的
无穷点贡献，则所得真实曲线 ζ 与 `ZKserG` 相等。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial PowerSeries Finset MulChar
open scoped BigOperators

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

/-- 第 `j+1` 层的实际仿射点数。层索引后移一位以避免零次域扩张。 -/
noncomputable def kummerAffineLayer (p m : ℕ) [Fact p.Prime] [CharP k p]
    (D : k[X]) (j : ℕ) : ℂ :=
  (NaffK (F := FiniteField.Extension k p (j + 1)) m
    (D.map (algebraMap k (FiniteField.Extension k p (j + 1)))) : ℂ)

/-- 实际仿射点数指数级数。 -/
noncomputable def kummerAffineSSer (p m : ℕ) [Fact p.Prime] [CharP k p]
    (D : k[X]) : ℂ⟦X⟧ :=
  PowerSeries.mk fun j =>
    if j = 0 then 0 else kummerAffineLayer p m D (j - 1) / (j : ℂ)

/-- 含唯一无穷远点的实际曲线 ζ：仿射指数级数乘 `(1−u)⁻¹`。 -/
noncomputable def kummerCurveZeta (p m : ℕ) [Fact p.Prime] [CharP k p]
    (D : k[X]) : ℂ⟦X⟧ :=
  (PowerSeries.exp ℂ).subst (kummerAffineSSer p m D) * geomOne

/-- 实际曲线 ζ 的对数导数系数，第 `j` 项为第 `j+1` 层总点数。 -/
noncomputable def kummerCurveDeriv (p m : ℕ) [Fact p.Prime] [CharP k p]
    (D : k[X]) : ℂ⟦X⟧ :=
  PowerSeries.mk fun j => kummerAffineLayer p m D j + 1

theorem hasSubst_kummerAffineSSer (p m : ℕ) [Fact p.Prime] [CharP k p] (D : k[X]) :
    HasSubst (kummerAffineSSer p m D) :=
  HasSubst.of_constantCoeff_zero' (by simp [kummerAffineSSer])

theorem constantCoeff_kummerAffineSSer (p m : ℕ) [Fact p.Prime] [CharP k p]
    (D : k[X]) : PowerSeries.constantCoeff (kummerAffineSSer p m D) = 0 := by
  simp [kummerAffineSSer]

theorem derivative_kummerAffineSSer (p m : ℕ) [Fact p.Prime] [CharP k p]
    (D : k[X]) : d⁄dX (kummerAffineSSer p m D)
      = PowerSeries.mk fun j => kummerAffineLayer p m D j := by
  ext j
  rw [PowerSeries.coeff_derivative, kummerAffineSSer, PowerSeries.coeff_mk,
    PowerSeries.coeff_mk, if_neg (Nat.succ_ne_zero j)]
  push_cast
  field_simp

theorem derivative_kummerCurveZeta (p m : ℕ) [Fact p.Prime] [CharP k p]
    (D : k[X]) : d⁄dX (kummerCurveZeta p m D)
      = kummerCurveDeriv p m D * kummerCurveZeta p m D := by
  rw [kummerCurveZeta, Derivation.leibniz, deriv_geomOne,
    PowerSeries.derivative_subst (hasSubst_kummerAffineSSer p m D),
    PowerSeries.derivative_exp, derivative_kummerAffineSSer]
  simp only [smul_eq_mul]
  rw [kummerCurveDeriv]
  rw [show (PowerSeries.exp ℂ).subst (kummerAffineSSer p m D) * (geomOne * geomOne)
      + geomOne * ((PowerSeries.exp ℂ).subst (kummerAffineSSer p m D)
        * PowerSeries.mk fun j => kummerAffineLayer p m D j)
    = ((PowerSeries.mk fun j => kummerAffineLayer p m D j) + geomOne)
      * ((PowerSeries.exp ℂ).subst (kummerAffineSSer p m D) * geomOne) by ring]
  congr 2

theorem constantCoeff_kummerCurveZeta (p m : ℕ) [Fact p.Prime] [CharP k p]
    (D : k[X]) : PowerSeries.constantCoeff (kummerCurveZeta p m D) = 1 := by
  rw [kummerCurveZeta, map_mul]
  have hc0 : MvPowerSeries.constantCoeff (kummerAffineSSer p m D) = 0 :=
    constantCoeff_kummerAffineSSer p m D
  have hc : PowerSeries.constantCoeff ((PowerSeries.exp ℂ).subst (kummerAffineSSer p m D)) = 1 := by
    change MvPowerSeries.constantCoeff ((PowerSeries.exp ℂ).subst (kummerAffineSSer p m D)) = 1
    rw [PowerSeries.constantCoeff_subst (hasSubst_kummerAffineSSer p m D)]
    rw [finsum_eq_single _ 0]
    · simp [hc0, PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_exp]
    · intro d hd
      have hd0 : 0 < d := Nat.pos_of_ne_zero hd
      have hpow : MvPowerSeries.constantCoeff (kummerAffineSSer p m D ^ d) = 0 := by
        exact map_pow MvPowerSeries.constantCoeff (kummerAffineSSer p m D) d ▸
          (by rw [hc0, zero_pow hd0.ne'])
      rw [hpow, smul_zero]
  rw [hc, one_mul]
  change PowerSeries.constantCoeff (geomOne : ℂ⟦X⟧) = 1
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, geomOne_eq_Gs, coeff_Gs]
  norm_num

/-- **`ZKserG` 与真实曲线 ζ 的逐层会合**。 -/
theorem kummerCurveZeta_eq_ZKserG (p m : ℕ) [Fact p.Prime] [CharP k p]
    (D : k[X]) (hm : m ∣ Fintype.card kˣ) (hm0 : 0 < m) :
    kummerCurveZeta p m D = ZKserG (k := k) (m := m) D := by
  have hder : kummerCurveDeriv p m D = SKderivG (k := k) (m := m) D := by
    ext j
    rw [kummerCurveDeriv, SKderivG, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    let K := FiniteField.Extension k p (j + 1)
    have hcardK : Fintype.card K = Fintype.card k ^ (j + 1) := by
      rw [Fintype.card_eq_nat_card, FiniteField.natCard_extension (k := k) p (j + 1),
        ← Nat.card_eq_fintype_card]
    have hbridge := NaffK_eq_NKG (k := k) (K := K) (m := m) D hm hm0 hcardK
      (Nat.succ_pos j)
    change kummerAffineLayer p m D j + 1 = NKG (k := k) (m := m) D (j + 1)
    rw [kummerAffineLayer]
    linear_combination hbridge
  have hcurve := derivative_kummerCurveZeta p m D
  rw [hder] at hcurve
  symm
  exact eq_of_derivative_eq_mul (derivative_ZKserG D) hcurve
    (by rw [constantCoeff_ZKserG D, constantCoeff_kummerCurveZeta p m D])

end Kummer
end FormalDerivativeRiemann
