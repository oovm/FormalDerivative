import FormalDerivativeRiemann.KummerCubicNonSplitSingle
import FormalDerivativeRiemann.KummerCubicEvenPowerSum
import FormalDerivativeRiemann.KummerZetaMonicGen

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 非分裂底域的真实逐层 ζ 与单因子偶替换（逻辑块 S57）

`q ≡ 2 (mod 3)` 时底域没有非平凡三次特征，不能套用 S40 的空乘积。
本文件直接从曲线的仿射点数定义逐层 zeta 读数。为避免 `Extension F p 0`
不存在，`cubicNonSplitLayer D j` 表示第 `j+1` 层的点数。

奇数层只有几何项；第 `2r` 层的误差是两个扩域特征的 `BQ_r` 之和。
后续与 `Lψ(u²)` 的对数导数比较，并用 ODE 唯一性识别 zeta。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial PowerSeries Finset MulChar
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable (p : ℕ) [Fact p.Prime] [CharP F p]

/-- 非分裂底域第 `j+1` 层的实际仿射点数，嵌入为复数。 -/
noncomputable def cubicNonSplitLayer (D : F[X]) (j : ℕ) : ℂ :=
  (NaffK (F := FiniteField.Extension F p (j + 1)) 3
    (D.map (algebraMap F (FiniteField.Extension F p (j + 1)))) : ℂ)

/-- 实际仿射点数指数的级数（常数项为 `0`，与 `SSKserG` 一致）。 -/
noncomputable def cubicNonSplitSSer (D : F[X]) : ℂ⟦X⟧ :=
  PowerSeries.mk fun j =>
    if j = 0 then 0 else cubicNonSplitLayer p D (j - 1) / (j : ℂ)

/-- 实际逐层 zeta：`exp(Σ_{j≥1} N_aff^{(j)} u^j/j)`。 -/
noncomputable def cubicNonSplitZeta (D : F[X]) : ℂ⟦X⟧ :=
  (PowerSeries.exp ℂ).subst (cubicNonSplitSSer p D)

/-- 实际逐层 zeta 的对数导数右侧级数；系数 `j` 是第 `j+1` 层点数。 -/
noncomputable def cubicNonSplitDeriv (D : F[X]) : ℂ⟦X⟧ :=
  PowerSeries.mk fun j => cubicNonSplitLayer p D j

/-- 第 `j+1` 层为奇数层时，仿射点数为 `q^(j+1)`。 -/
theorem cubicNonSplitLayer_odd {D : F[X]} {j : ℕ}
    (hq : Fintype.card F % 3 = 2) (hj : (j + 1) % 2 = 1) :
    cubicNonSplitLayer p D j = (Fintype.card F : ℂ) ^ (j + 1) := by
  let K := FiniteField.Extension F p (j + 1)
  have hcard : Fintype.card K = Fintype.card F ^ (j + 1) := by
    rw [Fintype.card_eq_nat_card, FiniteField.natCard_extension (k := F) p (j + 1),
      ← Nat.card_eq_fintype_card]
  have hN := NaffK_three_odd_layer (K := K) (q := Fintype.card F) (j := j + 1)
    hq hj hcard (D.map (algebraMap F K))
  change (NaffK 3 (D.map (algebraMap F K)) : ℂ) = (Fintype.card F : ℂ) ^ (j + 1)
  rw [hN]
  norm_cast

/-- 第 `2r` 层的误差等于两个扩域特征的 `BQ_r` 之和。 -/
theorem cubicNonSplitLayer_even {D : F[X]} (hq : Fintype.card F % 3 = 2)
    (r : ℕ) [NeZero r] :
    cubicNonSplitLayer p D (2 * r - 1) - (Fintype.card F : ℂ) ^ (2 * r)
      = ∑ ψ ∈ (Finset.univ : Finset (Xm (FiniteField.Extension F p 2) 3)).erase
          (oneXm (FiniteField.Extension F p 2) 3),
          BQ (kummerRes ψ.1
            (D.map (algebraMap F (FiniteField.Extension F p 2)))) r := by
  cases r with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ s =>
    have h := NaffK_three_even_layer (p := p) hq (s + 1) D
    simpa [cubicNonSplitLayer, Nat.mul_succ, Nat.add_assoc] using h

/-- `cubicNonSplitSSer` 的导数是逐层点数额。 -/
theorem derivative_cubicNonSplitSSer (D : F[X]) :
    d⁄dX (cubicNonSplitSSer p D) = cubicNonSplitDeriv p D := by
  ext n
  rw [PowerSeries.coeff_derivative, cubicNonSplitSSer, PowerSeries.coeff_mk,
    cubicNonSplitDeriv, PowerSeries.coeff_mk, if_neg (Nat.succ_ne_zero n)]
  have hsub : n + 1 - 1 = n := by omega
  rw [hsub]
  push_cast
  field_simp

theorem hasSubst_cubicNonSplitSSer (D : F[X]) :
    HasSubst (cubicNonSplitSSer p D) :=
  HasSubst.of_constantCoeff_zero' (by simp [cubicNonSplitSSer])

theorem constantCoeff_cubicNonSplitSSer (D : F[X]) :
    PowerSeries.constantCoeff (cubicNonSplitSSer p D) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, cubicNonSplitSSer,
    PowerSeries.coeff_mk]
  exact if_pos rfl

theorem constantCoeff_cubicNonSplitZeta (D : F[X]) :
    PowerSeries.constantCoeff (cubicNonSplitZeta p D) = 1 := by
  have h := PowerSeries.constantCoeff_subst_of_constantCoeff_zero
    (a := cubicNonSplitSSer p D) (constantCoeff_cubicNonSplitSSer p D)
    (PowerSeries.exp ℂ)
  rw [cubicNonSplitZeta]
  change MvPowerSeries.constantCoeff
    (PowerSeries.subst (cubicNonSplitSSer p D) (PowerSeries.exp ℂ)) = 1
  simpa using h

/-- 实际 zeta 满足其点数对数导数 ODE。 -/
theorem derivative_cubicNonSplitZeta (D : F[X]) :
    d⁄dX (cubicNonSplitZeta p D)
      = cubicNonSplitDeriv p D * cubicNonSplitZeta p D := by
  rw [cubicNonSplitZeta,
    PowerSeries.derivative_subst (hasSubst_cubicNonSplitSSer p D),
    PowerSeries.derivative_exp, derivative_cubicNonSplitSSer, mul_comm]

end Kummer
end FormalDerivativeRiemann
