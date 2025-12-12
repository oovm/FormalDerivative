import FormalDerivativeRiemann.FunctionFieldZeta
import FormalDerivativeRiemann.OddCharEuler
import FormalDerivativeRiemann.LInverseRoots

set_option maxHeartbeats 2000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 一般乘法特征的 Euler 乘积（逻辑块 E2）

对任意乘法特征 `χ : k[X] → ℂ`（`χ 1 = 1`、`χ (fg) = χ f · χ g`），其 L 级数

`Lχ(u) = Σ_{n≥0} AQ χ n · u^n`（`AQ χ n` 是首一 `n` 次多项式的特征和）

满足 `Lχ = exp(Σ_{j≥1} BQ χ j · u^j / j)`，其中
`BQ χ j = Σ_{d | j} d · Σ_{deg P = d} χ(P)^{j/d}` 是素位（首一不可约式）的
对数导数系数。这就是 Euler 乘积

`Lχ(u) = ∏_P (1 − χ(P) u^{deg P})^{-1}`

的幂级数形式。证明：两边满足同一 ODE `f' = Bshift · f`、常数项都为 1，
由 `eq_of_derivative_eq_mul` 得到；系数层面用 `double_countingQ`。
-/

namespace FormalDerivativeRiemann

open Polynomial PowerSeries Finset
open scoped BigOperators

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

/-- 一般乘法特征的 L 级数。 -/
noncomputable def LcharSer (χ : k[X] → ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n => AQ χ n

/-- Euler 侧的对数导数级数 `Σ_j B_j u^{j−1}`。 -/
noncomputable def Bshift (χ : k[X] → ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n => BQ χ (n + 1)

/-- Euler 侧的对数级数 `Σ_{j≥1} B_j u^j / j`。 -/
noncomputable def BcharSer (χ : k[X] → ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun j => if j = 0 then 0 else BQ χ j / (j : ℂ)

/-- `AQ χ 0 = 1`。 -/
theorem AQ_zero_eq_one {χ : k[X] → ℂ} (hχ1 : χ 1 = 1) : AQ χ 0 = 1 := by
  classical
  unfold AQ
  have h1 : monicFinsetQ (k := k) 0 = {1} := by
    ext f
    rw [mem_monicFinsetQ, Finset.mem_singleton]
    constructor
    · rintro ⟨hfm, hfd⟩
      have hC : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hfd
      rw [hC]
      have hc : f.coeff 0 = 1 := by
        have h := Polynomial.coeff_natDegree (p := f)
        rw [hfd] at h
        rw [h]
        exact hfm
      rw [hc, Polynomial.C_1]
    · rintro rfl
      exact ⟨Polynomial.leadingCoeff_one, Polynomial.natDegree_one⟩
  rw [h1, Finset.sum_singleton]
  exact hχ1

/-- **导数读数**：`d Lχ = Bshift · Lχ`（系数层面即 `double_countingQ`）。 -/
theorem derivative_Lser {χ : k[X] → ℂ} (hχ1 : χ 1 = 1)
    (hχmul : ∀ P Q : k[X], χ (P * Q) = χ P * χ Q) :
    d⁄dX (LcharSer χ) = Bshift χ * LcharSer χ := by
  classical
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul]
  rw [Bshift, LcharSer]
  simp only [PowerSeries.coeff_mk]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => BQ χ (i + 1) * AQ χ j) n]
  have hdc := double_countingQ (χ := χ) hχ1 hχmul (n + 1) (by omega)
  rw [← sum_range_succ_eq_sum_Icc (fun j => BQ χ j * AQ χ (n + 1 - j)) (n + 1)] at hdc
  have hsum : (∑ i ∈ Finset.range (n + 1), BQ χ (i + 1) * AQ χ (n - i))
      = ∑ i ∈ Finset.range (n + 1), BQ χ (i + 1) * AQ χ (n + 1 - (i + 1)) := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [show n + 1 - (i + 1) = n - i from by omega]
  rw [hsum, ← hdc]
  push_cast
  ring

/-- `d BcharSer = Bshift`。 -/
theorem derivative_Bser (χ : k[X] → ℂ) : d⁄dX (BcharSer χ) = Bshift χ := by
  classical
  ext n
  rw [PowerSeries.coeff_derivative, BcharSer, PowerSeries.coeff_mk, Bshift,
    PowerSeries.coeff_mk, if_neg (Nat.succ_ne_zero n)]
  push_cast
  field_simp

theorem constantCoeff_Bser (χ : k[X] → ℂ) :
    PowerSeries.constantCoeff (BcharSer χ) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, BcharSer, PowerSeries.coeff_mk]
  simp

theorem hasSubst_Bser (χ : k[X] → ℂ) : HasSubst (BcharSer χ) :=
  HasSubst.of_constantCoeff_zero' (constantCoeff_Bser χ)

/-- exp 侧满足同一 ODE。 -/
theorem derivative_expBser (χ : k[X] → ℂ) :
    d⁄dX ((PowerSeries.exp ℂ).subst (BcharSer χ))
      = Bshift χ * ((PowerSeries.exp ℂ).subst (BcharSer χ)) := by
  rw [PowerSeries.derivative_subst (hasSubst_Bser χ), PowerSeries.derivative_exp,
    derivative_Bser, mul_comm]

theorem constantCoeff_expBser (χ : k[X] → ℂ) :
    PowerSeries.constantCoeff ((PowerSeries.exp ℂ).subst (BcharSer χ)) = 1 := by
  have h := PowerSeries.constantCoeff_subst_of_constantCoeff_zero
    (a := BcharSer χ) (constantCoeff_Bser χ) (PowerSeries.exp ℂ)
  change MvPowerSeries.constantCoeff
    (PowerSeries.subst (BcharSer χ) (PowerSeries.exp ℂ)) = 1
  simpa using h

theorem constantCoeff_Lser {χ : k[X] → ℂ} (hχ1 : χ 1 = 1) :
    PowerSeries.constantCoeff (LcharSer χ) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, LcharSer, PowerSeries.coeff_mk]
  exact AQ_zero_eq_one hχ1

/-- **Euler 乘积（幂级数形式）**：
`Σ_n AQ χ n u^n = exp(Σ_{j≥1} BQ χ j u^j / j) = ∏_P (1 − χ(P)u^{deg P})^{-1}`。 -/
theorem Lser_eq_exp_Bser {χ : k[X] → ℂ} (hχ1 : χ 1 = 1)
    (hχmul : ∀ P Q : k[X], χ (P * Q) = χ P * χ Q) :
    LcharSer χ = (PowerSeries.exp ℂ).subst (BcharSer χ) :=
  eq_of_derivative_eq_mul (derivative_Lser hχ1 hχmul) (derivative_expBser χ)
    (by rw [constantCoeff_Lser hχ1, constantCoeff_expBser])

/-- Euler 系数即素位和：`BQ χ j = Σ_{d|j} d·Σ_{deg P = d} χ(P)^{j/d}`。 -/
theorem BQ_eq_place_sum (χ : k[X] → ℂ) (j : ℕ) :
    BQ χ j = ∑ d ∈ j.divisors, (d : ℂ) *
      ∑ P ∈ irrMonicFinsetQ (k := k) d, χ P ^ (j / d) := rfl

end FormalDerivativeRiemann
