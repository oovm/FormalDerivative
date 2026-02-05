import FormalDerivativeSchanuel.Positive.CarlitzLogGen
import FormalDerivativeSchanuel.Positive.CarlitzBinaryInstanceG

/-!
# `L_β` 级数：Papanikolas 短证明的第一层（25 号 · 判据无条件化）

对 `β ∈ k∞`，定义 **Papanikolas 的 `L_β` 级数**

`L_β(t) = Σ_k β^{q^k} · t^{q^k}/L_k`，

即把 Carlitz 对数级数 `log_C(X) = Σ_k X^{q^k}/L_k` 的变量按 `X ↦ β·t` 换元。
在 Mathlib 中这恰是 `PowerSeries.rescale β (logCarlitzSeries F)`（系数
`[t^n] = β^n·[X^n]log_C`）。

本块交付：

* 定义 `logBetaSeriesG β`（`rescale` 形式）；
* 系数：`[t^{q^k}] L_β = β^{q^k}/L_k`，非 `q` 幂次项为零，常数项为零；
* `β = 1` 退回 `logCarlitzSeries`；
* 对数求值意义下的值 `logBetaEvalG β = log_C(β·θ)`。

`L_β` 是 Papanikolas 短证明（`L_β` 级数 / 下降 / ABP 提升）的起点：
`L_β(θ) = log_C(βθ)`，故对 `α = e_C(λ)` 取 `β = α/θ` 得 `L_β(θ) = λ`。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace OmegaGen

variable (F : Type*) [Field F] [Fintype F]

/-- **`L_β` 级数**：`L_β(t) = Σ_k β^{q^k} t^{q^k}/L_k = log_C(β t)`（幂级数层）。 -/
noncomputable def logBetaSeriesG (β : LaurentSeries F) : PowerSeries (LaurentSeries F) :=
  PowerSeries.rescale β (logCarlitzSeries F)

/-- 幂次项系数：`[t^{q^k}] L_β = β^{q^k}/L_k`。 -/
theorem coeff_logBetaSeriesG_pow (β : LaurentSeries F) (k : ℕ) :
    PowerSeries.coeff (Fintype.card F ^ k) (logBetaSeriesG F β)
      = β ^ (Fintype.card F ^ k) * (carlitzLGen F k)⁻¹ := by
  rw [logBetaSeriesG, PowerSeries.coeff_rescale, coeff_logCarlitzSeries_pow]

/-- 非幂次项系数为零。 -/
theorem coeff_logBetaSeriesG_not_pow (β : LaurentSeries F) (n : ℕ)
    (hn : ∀ k, n ≠ Fintype.card F ^ k) :
    PowerSeries.coeff n (logBetaSeriesG F β) = 0 := by
  rw [logBetaSeriesG, PowerSeries.coeff_rescale, coeff_logCarlitzSeries_not_pow F n hn,
    mul_zero]

/-- 常数项为零。 -/
theorem coeff_logBetaSeriesG_zero (β : LaurentSeries F) :
    PowerSeries.coeff 0 (logBetaSeriesG F β) = 0 :=
  coeff_logBetaSeriesG_not_pow F β 0 fun k hk => by
    have hpos : 0 < Fintype.card F ^ k :=
      pow_pos (by have := two_le_card F; omega) k
    omega

/-- `β = 1` 退回 Carlitz 对数级数。 -/
theorem logBetaSeriesG_one : logBetaSeriesG F 1 = logCarlitzSeries F := by
  rw [logBetaSeriesG, PowerSeries.rescale_one]
  rfl

/-- **`L_β` 在对数求值意义下的值**：`logBetaEvalG β = log_C(β·θ)`。 -/
noncomputable def logBetaEvalG (β : LaurentSeries F) : LaurentSeries F :=
  logCarlitzEval F (β * thetaG F)

/-! ## 二元实例的 `L_β` 值 -/

/-- `λ₁ = log_C(u)` 是 `β = u²` 的 `L_β` 值：`L_{u²}(θ) = log_C(u²θ) = log_C(u)`。 -/
theorem logBetaEvalG_uG_sq : logBetaEvalG F ((uG F) ^ 2) = lamG₁ F := by
  rw [logBetaEvalG, lamG₁]
  congr 1
  rw [pow_two, mul_assoc, mul_comm (uG F) (thetaG F), thetaG_mul_uG, mul_one]

/-- `λ₂ = log_C(w)` 是 `β = u·w` 的 `L_β` 值：`L_{uw}(θ) = log_C(w)`。 -/
theorem logBetaEvalG_uG_mul_wG :
    logBetaEvalG F (uG F * wG (F := F)) = lamG₂ F := by
  rw [logBetaEvalG, lamG₂]
  congr 1
  rw [mul_assoc, mul_comm (wG (F := F)) (thetaG F), ← mul_assoc,
    mul_comm (uG F) (thetaG F), thetaG_mul_uG, one_mul]

end OmegaGen
end Positive
end FormalDerivativeSchanuel
