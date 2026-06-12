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

/-- 含唯一无穷点的射影曲线逐层点数：仿射点加一个无穷点。 -/
noncomputable def cubicNonSplitCurveLayer (D : F[X]) (j : ℕ) : ℂ :=
  cubicNonSplitLayer p D j + 1

/-- 实际曲线 zeta：仿射点数指数再乘唯一无穷点的因子 `(1-u)⁻¹`。 -/
noncomputable def cubicNonSplitZeta (D : F[X]) : ℂ⟦X⟧ :=
  (PowerSeries.exp ℂ).subst (cubicNonSplitSSer p D) * geomOne

/-- 实际曲线 zeta 的对数导数右侧级数；系数 `j` 是第 `j+1` 层点数。 -/
noncomputable def cubicNonSplitDeriv (D : F[X]) : ℂ⟦X⟧ :=
  PowerSeries.mk fun j => cubicNonSplitCurveLayer p D j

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

/-- `cubicNonSplitSSer` 的导数是逐层仿射点数额。 -/
theorem derivative_cubicNonSplitSSer (D : F[X]) :
    d⁄dX (cubicNonSplitSSer p D) = PowerSeries.mk (cubicNonSplitLayer p D) := by
  ext n
  rw [PowerSeries.coeff_derivative, cubicNonSplitSSer, PowerSeries.coeff_mk,
    PowerSeries.coeff_mk, if_neg (Nat.succ_ne_zero n)]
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
  rw [cubicNonSplitZeta, map_mul]
  change MvPowerSeries.constantCoeff
    (PowerSeries.subst (cubicNonSplitSSer p D) (PowerSeries.exp ℂ))
      * PowerSeries.constantCoeff geomOne = 1
  have h1 : MvPowerSeries.constantCoeff
      (PowerSeries.subst (cubicNonSplitSSer p D) (PowerSeries.exp ℂ)) = 1 := by
    rw [h]
    change PowerSeries.constantCoeff (PowerSeries.exp ℂ) = 1
    exact PowerSeries.constantCoeff_exp
  rw [h1]
  have hg : PowerSeries.constantCoeff geomOne = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, geomOne_eq_Gs, coeff_Gs]
    norm_num
  rw [hg, mul_one]

/-- 实际曲线 zeta 满足其点数对数导数 ODE。 -/
theorem derivative_cubicNonSplitZeta (D : F[X]) :
    d⁄dX (cubicNonSplitZeta p D)
      = cubicNonSplitDeriv p D * cubicNonSplitZeta p D := by
  let Zaff : ℂ⟦X⟧ := (PowerSeries.exp ℂ).subst (cubicNonSplitSSer p D)
  have hZaff : d⁄dX Zaff = PowerSeries.mk (cubicNonSplitLayer p D) * Zaff := by
    dsimp only [Zaff]
    rw [PowerSeries.derivative_subst (hasSubst_cubicNonSplitSSer p D),
      PowerSeries.derivative_exp, derivative_cubicNonSplitSSer, mul_comm]
  have hd : d⁄dX (cubicNonSplitZeta p D)
      = d⁄dX Zaff * geomOne + Zaff * (geomOne * geomOne) := by
    rw [cubicNonSplitZeta, Derivation.leibniz, deriv_geomOne]
    simp only [smul_eq_mul]
    ring
  rw [hd, hZaff]
  change PowerSeries.mk (cubicNonSplitLayer p D) * Zaff * geomOne
      + Zaff * (geomOne * geomOne)
    = PowerSeries.mk (fun j => cubicNonSplitLayer p D j + 1) * (Zaff * geomOne)
  have hone : PowerSeries.mk (fun _ => 1) = geomOne := by
    rw [geomOne_eq_Gs]
    ext n
    rw [PowerSeries.coeff_mk, coeff_Gs]
    simp
  rw [show PowerSeries.mk (fun j => cubicNonSplitLayer p D j + 1)
    = PowerSeries.mk (cubicNonSplitLayer p D) + PowerSeries.mk (fun _ => 1) by
      ext j; simp]
  rw [hone]
  ring

/-! ## 偶替换 L 因子的对数导数 -/

/-- `Lψ(u²)` 的幂级数形式。 -/
noncomputable def cubicNonSplitLEven (ψ : Xm (FiniteField.Extension F p 2) 3)
    (D : F[X]) (d : ℕ) : ℂ⟦X⟧ :=
  PowerSeries.subst (PowerSeries.X ^ 2)
    (LserGenR ψ (D.map (algebraMap F (FiniteField.Extension F p 2))) d)

/-- 候选曲线 zeta：`Lψ(u²)/((1-u)(1-qu))`。 -/
noncomputable def cubicNonSplitZetaRat (ψ : Xm (FiniteField.Extension F p 2) 3)
    (D : F[X]) (d : ℕ) : ℂ⟦X⟧ :=
  cubicNonSplitLEven p ψ D d * geomOne * geomGeom (Fintype.card F : ℂ)

/-- 偶替换幂级数对应多项式 `L(X²)`。 -/
theorem cubicNonSplitLEven_eq_coe (ψ : Xm (FiniteField.Extension F p 2) 3)
    (D : F[X]) (d : ℕ) :
    cubicNonSplitLEven p ψ D d
      = ((LpolyGenR ψ (D.map (algebraMap F (FiniteField.Extension F p 2))) d).comp
          (Polynomial.X ^ 2) : ℂ⟦X⟧) := by
  rw [cubicNonSplitLEven, LserGenR,
    PowerSeries.subst_coe (PowerSeries.HasSubst.X_pow (by norm_num))]
  rw [Polynomial.comp_eq_aeval]
  induction LpolyGenR ψ (D.map (algebraMap F (FiniteField.Extension F p 2))) d using
    Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, hf, hg]; norm_cast; rw [map_add]
  | monomial n a => simp [Polynomial.aeval_monomial]

/-- 多项式代入与求值一致。 -/
theorem eval_cubicNonSplitLEven (ψ : Xm (FiniteField.Extension F p 2) 3)
    (D : F[X]) (d : ℕ) (u : ℂ) :
    Polynomial.eval u (LpolyGenR ψ (D.map (algebraMap F (FiniteField.Extension F p 2))) d |>.comp
      (Polynomial.X ^ 2)) = cubicKummerEvenNumSingle (p := p) ψ D d u := by
  rw [Polynomial.eval_comp]
  change (LpolyGenR ψ _ d).eval ((Polynomial.X ^ 2 : ℂ[X]).eval u) = _
  simp only [Polynomial.eval_pow, Polynomial.eval_X]
  rfl

/-- Frobenius 不变的 Euler 特征也有相同的 `BQ`（由双计数递推归纳）。 -/
theorem BQ_eq_sq_of_nonSplit {D : F[X]} (hDpos : 0 < D.natDegree)
    (hq : Fintype.card F % 3 = 2)
    (ψ : Xm (FiniteField.Extension F p 2) 3) (r : ℕ) :
    BQ (kummerRes ψ.1 (D.map (algebraMap F (FiniteField.Extension F p 2)))) r
      = BQ (kummerRes (XmSq ψ).1
          (D.map (algebraMap F (FiniteField.Extension F p 2)))) r := by
  classical
  let K2 := FiniteField.Extension F p 2
  let E := D.map (algebraMap F K2)
  let χ := kummerRes ψ.1 E
  let χ' := kummerRes (XmSq ψ).1 E
  have hEpos : 0 < E.natDegree := by
    rwa [Polynomial.natDegree_map]
  have hAQ : ∀ n, AQ χ n = AQ χ' n := AQ_eq_sq_of_nonSplit (p := p) (D := D) hq ψ
  have hχ1 : χ 1 = 1 := kummerRes_one ψ.1 E
  have hχ'1 : χ' 1 = 1 := kummerRes_one (XmSq ψ).1 E
  have hχmul : ∀ P Q : K2[X], χ (P * Q) = χ P * χ Q :=
    fun P Q => kummerRes_mul ψ.1 E P Q hEpos
  have hχ'mul : ∀ P Q : K2[X], χ' (P * Q) = χ' P * χ' Q :=
    fun P Q => kummerRes_mul (XmSq ψ).1 E P Q hEpos
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    cases r with
    | zero => rfl
    | succ n =>
      have hdc := double_countingQ hχ1 hχmul (n + 1) (by omega)
      have hdc' := double_countingQ hχ'1 hχ'mul (n + 1) (by omega)
      have hpref : ∑ j ∈ Finset.Icc 1 n, BQ χ j * AQ χ (n + 1 - j)
          = ∑ j ∈ Finset.Icc 1 n, BQ χ' j * AQ χ' (n + 1 - j) := by
        refine Finset.sum_congr rfl (fun j hj => ?_)
        rw [Finset.mem_Icc] at hj
        rw [ih j (by omega), hAQ]
      have hleft : ((n + 1 : ℕ) : ℂ) * AQ χ (n + 1)
          = ((n + 1 : ℕ) : ℂ) * AQ χ' (n + 1) := by rw [hAQ]
      rw [hdc, hdc'] at hleft
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)] at hleft
      rw [hpref] at hleft
      have hlast : n + 1 - (n + 1) = 0 := by omega
      rw [hlast] at hleft
      have hAQ0 : AQ χ 0 = 1 := AQ_zero χ (kummerRes_one ψ.1 E)
      have hAQ'0 : AQ χ' 0 = 1 := AQ_zero χ' (kummerRes_one (XmSq ψ).1 E)
      rw [hAQ0, hAQ'0, mul_one, mul_one] at hleft
      exact add_left_cancel hleft

/-- `Lψ(u²)` 的导数等于 `Lψ(u²) · 2X·Bψ(X²)`。 -/
theorem derivative_cubicNonSplitLEven {D : F[X]} {d : ℕ}
    (hD : D.Monic) (hdeg : D.natDegree = d) (hd1 : 1 ≤ d) (hdmod : d % 3 ≠ 0)
    {ψ : Xm (FiniteField.Extension F p 2) 3} (hψ1 : ψ.1 ≠ 1) :
    d⁄dX (cubicNonSplitLEven p ψ D d)
      = cubicNonSplitLEven p ψ D d
        * (PowerSeries.C 2 * PowerSeries.X
          * PowerSeries.subst (PowerSeries.X ^ 2)
            (BserK ψ (D.map (algebraMap F (FiniteField.Extension F p 2))))) := by
  classical
  let K2 := FiniteField.Extension F p 2
  let E := D.map (algebraMap F K2)
  change d⁄dX (PowerSeries.subst (PowerSeries.X ^ 2) (LserGenR ψ E d))
    = PowerSeries.subst (PowerSeries.X ^ 2) (LserGenR ψ E d)
      * (PowerSeries.C 2 * PowerSeries.X
        * PowerSeries.subst (PowerSeries.X ^ 2) (BserK ψ E))
  have hEpos : 0 < E.natDegree := by
    rw [Polynomial.natDegree_map, hdeg]
    exact hd1
  have hvan : ∀ n : ℕ, d ≤ n → AQ (kummerRes ψ.1 E) n = 0 :=
    AQ_vanishing_three_square (p := p) hD hdeg hd1 hdmod (K := K2) hψ1
  have hLB := LserGenR_mul_BserK ψ E hEpos hvan
  have hsub : HasSubst (PowerSeries.X ^ 2 : ℂ⟦X⟧) :=
    PowerSeries.HasSubst.X_pow (by norm_num)
  rw [PowerSeries.derivative_subst hsub, ← hLB,
    PowerSeries.subst_mul hsub, PowerSeries.derivative_X_pow_succ]
  simp only [Nat.cast_one, Nat.cast_add, Nat.cast_ofNat, pow_one]
  let A : ℂ⟦X⟧ := PowerSeries.subst (PowerSeries.X ^ 2) (LserGenR ψ E d)
  let B : ℂ⟦X⟧ := PowerSeries.subst (PowerSeries.X ^ 2) (BserK ψ E)
  let C : ℂ⟦X⟧ := PowerSeries.C (1 + 1 : ℂ) * PowerSeries.X
  change A * B * (PowerSeries.C (1 + 1 : ℂ) * PowerSeries.X)
    = A * (PowerSeries.C (2 : ℂ) * PowerSeries.X * B)
  have h2 : (1 + 1 : ℂ) = 2 := by norm_num
  rw [h2]
  exact (mul_assoc A B _).trans (congrArg (fun z => A * z) (mul_comm B _))

end Kummer
end FormalDerivativeRiemann
