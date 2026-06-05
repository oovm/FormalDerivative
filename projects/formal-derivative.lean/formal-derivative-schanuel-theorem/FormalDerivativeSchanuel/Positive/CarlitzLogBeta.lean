import FormalDerivativeSchanuel.Positive.CarlitzLogGen
import FormalDerivativeSchanuel.Positive.CarlitzBinaryInstanceG
import FormalDerivativeSchanuel.Positive.OmegaTwistGen
import FormalDerivativeSchanuel.Positive.CarlitzInterpolation

/-!
# `L_β` 级数：Papanikolas 短证明的第一层（25 号 · 判据无条件化）

对 `β ∈ k∞`，定义 **Papanikolas 的 `L_β` 级数**

`L_β(t) = Σ_k β^{q^k} · t^{q^k}/L_k`，

即把 Carlitz 对数级数 `log_C(X) = Σ_k X^{q^k}/L_k` 的变量按 `X ↦ β·t` 换元。
在 Mathlib 中这恰是 `PowerSeries.rescale β (logCarlitzSeries F)`（系数
`[t^n] = β^n·[X^n]log_C`）。

本块交付：

* 定义 `logBetaSeriesG β`（`rescale` 形式）与代入形式 `L_β = subst (CβX) log_C`；
* 系数：`[t^{q^k}] L_β = β^{q^k}/L_k`，非 `q` 幂次项为零，常数项为零，一次项为 `β`；
* `β = 0` 给零级数，`β = 1` 退回 `logCarlitzSeries`；
* `β ↦ L_β` 对加法线性（特征 `p` 下 Frobenius 加性）；
* 对数求值意义下的值 `logBetaEvalG β = log_C(β·θ)`，二元实例
  `L_{u²}(θ) = λ₁`、`L_{uw}(θ) = λ₂`。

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

/-- `β = 0` 给出零级数。 -/
theorem logBetaSeriesG_zero : logBetaSeriesG F 0 = 0 := by
  apply PowerSeries.ext
  intro n
  rw [logBetaSeriesG, PowerSeries.coeff_rescale]
  rcases eq_or_ne n 0 with rfl | hn
  · rw [coeff_logCarlitzSeries_zero]
    simp
  · simp [hn]

/-- 一次项系数为 `β`（`L_0 = 1`）。 -/
theorem coeff_logBetaSeriesG_one (β : LaurentSeries F) :
    PowerSeries.coeff 1 (logBetaSeriesG F β) = β := by
  rw [show (1 : ℕ) = Fintype.card F ^ 0 from (pow_zero _).symm,
    coeff_logBetaSeriesG_pow, carlitzLGen_zero, inv_one, pow_zero, pow_one, mul_one]

/-- `β = 1` 退回 Carlitz 对数级数。 -/
theorem logBetaSeriesG_one : logBetaSeriesG F 1 = logCarlitzSeries F := by
  rw [logBetaSeriesG, PowerSeries.rescale_one]
  rfl

/-- **代入形式**：`L_β = log_C(β·X)`（幂级数代入）。 -/
theorem logBetaSeriesG_eq_subst (β : LaurentSeries F) :
    logBetaSeriesG F β
      = PowerSeries.subst (PowerSeries.C β * PowerSeries.X) (logCarlitzSeries F) := by
  rw [logBetaSeriesG, PowerSeries.rescale_eq_subst]
  congr 1
  rw [Algebra.smul_def]
  rfl

section Additive

variable (p f : ℕ) [Fact (Nat.Prime p)] [CharP F p]

/-- **`L_β` 对 `β` 加性**：`(β+γ)^{q^k} = β^{q^k} + γ^{q^k}`（`q` 是 `p` 的幂，
特征 `p` 下 Frobenius 加性），故 `L_{β+γ} = L_β + L_γ`。 -/
theorem logBetaSeriesG_add (hcard : Fintype.card F = p ^ f) (β γ : LaurentSeries F) :
    logBetaSeriesG F (β + γ) = logBetaSeriesG F β + logBetaSeriesG F γ := by
  apply PowerSeries.ext
  intro n
  by_cases hn : ∃ k, n = Fintype.card F ^ k
  · obtain ⟨k, rfl⟩ := hn
    rw [coeff_logBetaSeriesG_pow, map_add, coeff_logBetaSeriesG_pow,
      coeff_logBetaSeriesG_pow, ← add_mul]
    congr 1
    rw [show Fintype.card F ^ k = p ^ (f * k) from by rw [hcard, pow_mul],
      add_pow_char_pow]
  · rw [coeff_logBetaSeriesG_not_pow F (β + γ) n (fun k hk => hn ⟨k, hk⟩),
      map_add,
      coeff_logBetaSeriesG_not_pow F β n (fun k hk => hn ⟨k, hk⟩),
      coeff_logBetaSeriesG_not_pow F γ n (fun k hk => hn ⟨k, hk⟩), add_zero]

end Additive

section FunctionalEquationKernel

variable (p f : ℕ) [Fact (Nat.Prime p)] [CharP F p]

/-- **`L_β` 的代入核**：`G_β = θX + β^{q−1}·X^q`（函数方程
`L_β(θt + β^{q−1}t^q) = θ·L_β(t)` 的自变量）。 -/
noncomputable def thetaAddPowBeta (β : LaurentSeries F) : PowerSeries (LaurentSeries F) :=
  PowerSeries.C (thetaG F) * PowerSeries.X
    + PowerSeries.C (β ^ (Fintype.card F - 1)) * PowerSeries.X ^ Fintype.card F

/-- `G_β` 可代入（常数项为零）。 -/
theorem hasSubst_thetaAddPowBeta (β : LaurentSeries F) :
    PowerSeries.HasSubst (thetaAddPowBeta F β) := by
  refine PowerSeries.HasSubst.of_constantCoeff_zero' ?_
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, thetaAddPowBeta, map_add,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow]
  have hq0 : Fintype.card F ≠ 0 := by have := two_le_card F; omega
  have hq1 : Fintype.card F ≠ 1 := by have := two_le_card F; omega
  simp [hq1, Ne.symm hq0]

/-- **`L_β` 的函数方程**：`L_β(θt + β^{q−1}t^q) = θ·L_β(t)`，
即 `subst (θX + β^{q−1}X^q) L_β = C θ · L_β`。

证明走复合链：`L_β = subst (CβX) L`，故
`subst G_β L_β = subst (subst G_β (CβX)) L = subst (C(βθ)X + C(β^q)X^q) L`；
另一侧 `Cθ·L_β = subst (CβX) (Cθ·L) = subst (CβX) (subst G L) = subst (subst (CβX) G) L`，
而 `subst (CβX) G = C(βθ)X + C(β^q)X^q`（`G = θX + X^q`，换元后取 `q` 次幂）。 -/
theorem subst_thetaAddPowBeta_logBetaSeriesG (hcard : Fintype.card F = p ^ f)
    (β : LaurentSeries F) :
    PowerSeries.subst (thetaAddPowBeta F β) (logBetaSeriesG F β)
      = PowerSeries.C (thetaG F) * logBetaSeriesG F β := by
  have hB : PowerSeries.HasSubst (PowerSeries.C β * PowerSeries.X) := by
    have h : (PowerSeries.C β * PowerSeries.X : PowerSeries (LaurentSeries F))
        = β • PowerSeries.X := by
      rw [Algebra.smul_def]
      rfl
    rw [h]
    exact PowerSeries.HasSubst.smul_X' β
  have hG : PowerSeries.HasSubst
      (PowerSeries.C (thetaG F) * PowerSeries.X + PowerSeries.X ^ Fintype.card F) :=
    hasSubst_G F
  have hGβ : PowerSeries.HasSubst (thetaAddPowBeta F β) := hasSubst_thetaAddPowBeta F β
  have hL : PowerSeries.subst (thetaAddPowBeta F β) (PowerSeries.C β * PowerSeries.X)
      = PowerSeries.C (β * thetaG F) * PowerSeries.X
        + PowerSeries.C (β ^ Fintype.card F) * PowerSeries.X ^ Fintype.card F := by
    rw [PowerSeries.subst_mul hGβ, PowerSeries.subst_C, PowerSeries.subst_X hGβ,
      thetaAddPowBeta, mul_add]
    congr 1
    · rw [← mul_assoc]
      congr 1
      change MvPowerSeries.C β * MvPowerSeries.C (thetaG F) = MvPowerSeries.C (β * thetaG F)
      rw [← map_mul (MvPowerSeries.C)]
    · rw [← mul_assoc]
      congr 1
      rw [map_pow (PowerSeries.C), map_pow (PowerSeries.C)]
      change MvPowerSeries.C β * MvPowerSeries.C β ^ (Fintype.card F - 1)
        = MvPowerSeries.C β ^ Fintype.card F
      rw [← pow_succ', Nat.sub_add_cancel (by have := two_le_card F; omega)]
  have hR : PowerSeries.subst (PowerSeries.C β * PowerSeries.X)
        (PowerSeries.C (thetaG F) * PowerSeries.X + PowerSeries.X ^ Fintype.card F)
      = PowerSeries.C (β * thetaG F) * PowerSeries.X
        + PowerSeries.C (β ^ Fintype.card F) * PowerSeries.X ^ Fintype.card F := by
    rw [PowerSeries.subst_add hB, PowerSeries.subst_mul hB, PowerSeries.subst_C,
      PowerSeries.subst_X hB, PowerSeries.subst_pow hB, PowerSeries.subst_X hB]
    congr 1
    · rw [← mul_assoc]
      congr 1
      change MvPowerSeries.C (thetaG F) * MvPowerSeries.C β = MvPowerSeries.C (β * thetaG F)
      rw [← map_mul (MvPowerSeries.C), mul_comm]
    · change (PowerSeries.C β * PowerSeries.X) ^ Fintype.card F
        = PowerSeries.C (β ^ Fintype.card F) * PowerSeries.X ^ Fintype.card F
      change (MvPowerSeries.C β * MvPowerSeries.X ()) ^ Fintype.card F
        = MvPowerSeries.C (β ^ Fintype.card F) * MvPowerSeries.X () ^ Fintype.card F
      rw [mul_pow, ← map_pow (MvPowerSeries.C)]
  rw [logBetaSeriesG_eq_subst]
  rw [PowerSeries.subst_comp_subst_apply hB hGβ]
  have hmul' : PowerSeries.C (thetaG F)
        * PowerSeries.subst (PowerSeries.C β * PowerSeries.X) (logCarlitzSeries F)
      = PowerSeries.subst (PowerSeries.C β * PowerSeries.X)
          (PowerSeries.C (thetaG F) * logCarlitzSeries F) := by
    rw [PowerSeries.subst_mul hB, PowerSeries.subst_C]
    rfl
  rw [hmul']
  rw [← subst_theta_add_pow_logCarlitzSeries F p f hcard]
  rw [PowerSeries.subst_comp_subst_apply hG hB]
  rw [hL, hR]

/-- `frobK θ = θ^q`。 -/
theorem frobK_thetaG : frobK F (thetaG F) = (thetaG F) ^ Fintype.card F := by
  rw [show (thetaG F) ^ Fintype.card F
      = HahnSeries.single (-(Fintype.card F : ℤ)) (1 : F) from
    thetaG_pow_eq_single (Fintype.card F)]
  rw [thetaG_eq_single]
  rw [show frobK F (HahnSeries.single (-1 : ℤ) (1 : F))
      = HahnSeries.single (mulIntHom F (-1)) (1 : F) by
    rw [frobK_apply]
    exact HahnSeries.embDomain_single]
  congr 1
  simp only [mulIntHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  ring_nf

/-- **`σ`-扭转的代入核**：`G_β` 在 `frobK`（`u ↦ u^q`）下的像为
`θ^q·X + (frobK β)^{q−1}·X^q`。 -/
theorem map_frobK_thetaAddPowBeta (β : LaurentSeries F) :
    (thetaAddPowBeta F β).map (frobK F)
      = PowerSeries.C ((thetaG F) ^ Fintype.card F) * PowerSeries.X
        + PowerSeries.C ((frobK F β) ^ (Fintype.card F - 1))
            * PowerSeries.X ^ Fintype.card F := by
  change MvPowerSeries.map (frobK F) (thetaAddPowBeta F β)
      = PowerSeries.C ((thetaG F) ^ Fintype.card F) * PowerSeries.X
        + PowerSeries.C ((frobK F β) ^ (Fintype.card F - 1))
            * PowerSeries.X ^ Fintype.card F
  rw [thetaAddPowBeta, map_add]
  congr 1
  · rw [map_mul]
    change (MvPowerSeries.map (frobK F)) (MvPowerSeries.C (thetaG F))
        * (MvPowerSeries.map (frobK F)) (MvPowerSeries.X ())
      = PowerSeries.C ((thetaG F) ^ Fintype.card F) * PowerSeries.X
    rw [MvPowerSeries.map_C, MvPowerSeries.map_X, frobK_thetaG F]
    rfl
  · rw [map_mul]
    change (MvPowerSeries.map (frobK F)) (MvPowerSeries.C (β ^ (Fintype.card F - 1)))
        * (MvPowerSeries.map (frobK F)) (MvPowerSeries.X () ^ Fintype.card F)
      = PowerSeries.C ((frobK F β) ^ (Fintype.card F - 1)) * PowerSeries.X ^ Fintype.card F
    rw [MvPowerSeries.map_C, map_pow (frobK F),
      map_pow (MvPowerSeries.map (frobK F)), MvPowerSeries.map_X]
    rfl

/-- **`L_β` 的 `σ`-扭转函数方程**：对函数方程施加系数 Frobenius
`frobK : u ↦ u^q`，得
`subst (G_β.map frobK) (L_β.map frobK) = C(θ^q) · (L_β.map frobK)`。 -/
theorem map_frobK_subst_thetaAddPowBeta_logBetaSeriesG (hcard : Fintype.card F = p ^ f)
    (β : LaurentSeries F) :
    PowerSeries.subst ((thetaAddPowBeta F β).map (frobK F))
        ((logBetaSeriesG F β).map (frobK F))
      = PowerSeries.C ((thetaG F) ^ Fintype.card F)
        * (logBetaSeriesG F β).map (frobK F) := by
  change PowerSeries.subst (MvPowerSeries.map (frobK F) (thetaAddPowBeta F β))
      (PowerSeries.map (frobK F) (logBetaSeriesG F β))
    = PowerSeries.C ((thetaG F) ^ Fintype.card F)
      * PowerSeries.map (frobK F) (logBetaSeriesG F β)
  rw [← PowerSeries.map_subst (hasSubst_thetaAddPowBeta F β) (h := frobK F)
    (f := logBetaSeriesG F β)]
  rw [subst_thetaAddPowBeta_logBetaSeriesG F p f hcard β]
  rw [map_mul]
  change (MvPowerSeries.map (frobK F)) (MvPowerSeries.C (thetaG F))
      * (MvPowerSeries.map (frobK F)) (logBetaSeriesG F β)
    = PowerSeries.C ((thetaG F) ^ Fintype.card F)
      * (PowerSeries.map (frobK F)) (logBetaSeriesG F β)
  rw [MvPowerSeries.map_C, frobK_thetaG F]
  rfl

end FunctionalEquationKernel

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

/-- 两个二元实例的插值部分和在 `θ` 处分别收敛到 `lamG₁`、`lamG₂`。 -/
theorem tendsto_pellarinInterpolationPartial_binary
    (p f : ℕ) [Fact (Nat.Prime p)] [CharP F p] :
    Filter.Tendsto (pellarinInterpolationPartialG F (uG F)) Filter.atTop
      (nhds (lamG₁ F)) ∧
    Filter.Tendsto (pellarinInterpolationPartialG F (wG (F := F))) Filter.atTop
      (nhds (lamG₂ F)) := by
  constructor
  · apply tendsto_pellarinInterpolationPartial_at_theta
    exact summable_logCarlitzEval F (v_uG_eq F) (by norm_num)
  · apply tendsto_pellarinInterpolationPartial_at_theta
    exact summable_logCarlitzEval F (v_wG_eq F) (by norm_num)

end OmegaGen
end Positive
end FormalDerivativeSchanuel
