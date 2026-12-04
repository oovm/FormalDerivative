import FormalDerivativeSchanuel.Positive.CarlitzLogGen

/-!
# Pellarin 的 Carlitz 对数插值：有限乘积与 \(t=\theta\) 归一化

Pellarin 短证明使用的亚纯函数是

\[
\mathcal L_\beta(t)=\beta+\sum_{i\ge1}
\frac{(-1)^i\beta^{q^i}}{\prod_{j=1}^i(\theta^{q^j}-t)}.
\]

它与 `logBetaSeriesG β = log_C(βt)` 不是同一个对象。本文件先处理在 `t = θ`
处的有限和桥接。记 `D_i = ∏_{j=1}^i(θ^{q^j}-θ)`，现有对数分母为
`L_i = ∏_{j=1}^i(θ-θ^{q^j})`，故 `L_i = (-1)^i D_i`。于是插值部分和在 `θ`
处恰好是 `Σ_{i=0}^N β^{q^i}/L_i`。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace OmegaGen

variable (F : Type*) [Field F] [Fintype F]

/-- 插值分母在 `t = θ` 的有限乘积：`D_i = ∏_{j=1}^i(θ^{q^j}-θ)`。 -/
noncomputable def carlitzInterpolationDenomG (i : ℕ) : LaurentSeries F :=
  ∏ j ∈ Finset.range i,
    ((thetaG F) ^ (Fintype.card F ^ (j + 1)) - thetaG F)

@[simp]
theorem carlitzInterpolationDenomG_zero : carlitzInterpolationDenomG F 0 = 1 := by
  simp [carlitzInterpolationDenomG]

theorem carlitzInterpolationDenomG_succ (i : ℕ) :
    carlitzInterpolationDenomG F (i + 1)
      = ((thetaG F) ^ (Fintype.card F ^ (i + 1)) - thetaG F)
        * carlitzInterpolationDenomG F i := by
  rw [carlitzInterpolationDenomG, Finset.prod_range_succ,
    carlitzInterpolationDenomG]
  ring

/-- 两种有限乘积的符号关系：`L_i = (-1)^i D_i`。 -/
theorem carlitzLGen_eq_neg_one_pow_mul_interpolationDenom (i : ℕ) :
    carlitzLGen F i = (-1 : LaurentSeries F) ^ i * carlitzInterpolationDenomG F i := by
  induction i with
  | zero => simp [carlitzLGen_zero]
  | succ i ih =>
      rw [carlitzLGen_succ, carlitzInterpolationDenomG_succ, ih]
      rw [show (-1 : LaurentSeries F) ^ (i + 1) = (-1) ^ i * (-1) by
        rw [pow_succ]]
      ring

/-- 插值分母非零，因为它与已知非零的 `carlitzLGen` 只差符号。 -/
theorem carlitzInterpolationDenomG_ne_zero (i : ℕ) :
    carlitzInterpolationDenomG F i ≠ 0 := by
  intro hD
  have hL := carlitzLGen_eq_neg_one_pow_mul_interpolationDenom F i
  rw [hD, mul_zero] at hL
  exact carlitzLGen_ne_zero F i hL

/-- Pellarin 插值的有限部分和，在 `t = θ` 处取值。 -/
noncomputable def pellarinInterpolationPartialG (β : LaurentSeries F) : ℕ → LaurentSeries F
  | 0 => β
  | N + 1 => pellarinInterpolationPartialG β N
      + (-1 : LaurentSeries F) ^ (N + 1) * β ^ (Fintype.card F ^ (N + 1))
        * (carlitzInterpolationDenomG F (N + 1))⁻¹


/-- 现有 Carlitz 对数级数的有限部分和。 -/
noncomputable def carlitzLogPartialG (β : LaurentSeries F) : ℕ → LaurentSeries F
  | 0 => β
  | N + 1 => carlitzLogPartialG β N
      + β ^ (Fintype.card F ^ (N + 1)) * (carlitzLGen F (N + 1))⁻¹

/-- 符号幂的平方为一，因此其逆仍是自身。 -/
theorem inv_neg_one_pow (i : ℕ) :
    ((-1 : LaurentSeries F) ^ i)⁻¹ = (-1 : LaurentSeries F) ^ i := by
  have hsq : (-1 : LaurentSeries F) ^ i * (-1 : LaurentSeries F) ^ i = 1 := by
    rw [← pow_add, show i + i = 2 * i by omega, pow_mul]
    norm_num
  exact inv_eq_of_mul_eq_one_right hsq

/-- **逐项归一化**：Pellarin 第 `i` 项在 `θ` 处等于 `β^{q^i}/L_i`。 -/
theorem pellarinInterpolationTerm_at_theta (β : LaurentSeries F) (i : ℕ) :
    (-1 : LaurentSeries F) ^ i * β ^ (Fintype.card F ^ i)
        * (carlitzInterpolationDenomG F i)⁻¹
      = β ^ (Fintype.card F ^ i) * (carlitzLGen F i)⁻¹ := by
  rw [carlitzLGen_eq_neg_one_pow_mul_interpolationDenom, mul_inv,
    inv_neg_one_pow]
  ring

/-- **有限桥接**：Pellarin 插值部分和在 `θ` 处等于对数部分和。 -/
theorem pellarinInterpolationPartial_at_theta (β : LaurentSeries F) (N : ℕ) :
    pellarinInterpolationPartialG F β N = carlitzLogPartialG F β N := by
  induction N with
  | zero => rfl
  | succ N ih =>
      rw [pellarinInterpolationPartialG, carlitzLogPartialG, ih,
        pellarinInterpolationTerm_at_theta]

/-- 对数部分和就是有限范围上的标准求和。 -/
theorem carlitzLogPartialG_eq_sum_range (β : LaurentSeries F) (N : ℕ) :
    carlitzLogPartialG F β N
      = ∑ i ∈ Finset.range (N + 1),
        β ^ (Fintype.card F ^ i) * (carlitzLGen F i)⁻¹ := by
  induction N with
  | zero => simp [carlitzLogPartialG]
  | succ N ih =>
      rw [carlitzLogPartialG, ih]
      simp only [Finset.sum_range_succ, Nat.add_assoc]

/-- **极限桥接**：在 `β` 的对数级数可和时，Pellarin 部分和在 `t=θ` 处收敛到 `log_C β`。 -/
theorem tendsto_pellarinInterpolationPartial_at_theta
    {β : LaurentSeries F}
    (hsum : Summable (fun i : ℕ =>
      β ^ (Fintype.card F ^ i) * (carlitzLGen F i)⁻¹)) :
    Filter.Tendsto (pellarinInterpolationPartialG F β) Filter.atTop
      (nhds (logCarlitzEval F β)) := by
  have hrange := hsum.hasSum.tendsto_sum_nat
  have hshift := hrange.comp (Filter.tendsto_add_atTop_nat 1)
  change Filter.Tendsto _ Filter.atTop (nhds (logCarlitzEval F β))
  rw [logCarlitzEval]
  convert hshift using 1
  funext N
  rw [pellarinInterpolationPartial_at_theta, carlitzLogPartialG_eq_sum_range]
  rfl

end OmegaGen
end Positive
end FormalDerivativeSchanuel
