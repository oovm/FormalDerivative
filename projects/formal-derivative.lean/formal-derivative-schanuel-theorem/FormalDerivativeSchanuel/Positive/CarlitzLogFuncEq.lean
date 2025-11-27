import FormalDerivativeSchanuel.Positive.CarlitzEvalGSmul

/-!
# Carlitz 对数函数方程（求值层，一般 q）

在收敛球 `v(z) = exp m`、`m ≤ 0` 上证明
`log_C(θz + z^q) = θ·log_C(z)`（Carlitz 模同态：`log_C ∘ C_θ = θ·log_C`）。

证明结构：
* `v(θz + z^q) = exp(m+1)`（`m ≤ 0` 时两项赋值不同）；
* 展开 `(θz+z^q)^{q^n} = θ^{q^n}z^{q^n} + z^{q^{n+1}}`，`tsum` 拆分；
* 移位 `tsum`（`tsum_eq_zero_add`）与分母递归
  `L_n⁻¹ = (θ − θ^{q^{n+1}})·L_{n+1}⁻¹` 合并出 `θ·log_C(z)`。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace OmegaGen

open Filter
open scoped Topology WithZeroTopology

variable (F : Type*) [Field F] [Fintype F]

/-- `(z^q)^{q^n} = z^{q^{n+1}}`。 -/
theorem pow_pow_card_pow (z : LaurentSeries F) (n : ℕ) :
    (z ^ Fintype.card F) ^ (Fintype.card F ^ n) = z ^ (Fintype.card F ^ (n + 1)) := by
  rw [← pow_mul, pow_succ, mul_comm]

/-- **关键赋值**：`v(θz + z^q) = exp(m+1)`（`v z = exp m`、`m ≤ 0`、`z ≠ 0`）。 -/
theorem v_theta_mul_add_pow {z : LaurentSeries F} {m : ℤ}
    (hz : z ≠ 0) (hm : Valued.v z = (WithZero.exp m : WithZero (Multiplicative ℤ)))
    (hm0 : m ≤ 0) :
    Valued.v ((thetaG F) * z + z ^ (Fintype.card F)) = WithZero.exp (m + 1) := by
  have hzq : z ^ (Fintype.card F) ≠ 0 := pow_ne_zero _ hz
  have h1 : Valued.v ((thetaG F) * z) = WithZero.exp (m + 1) := by
    rw [Valuation.map_mul, v_thetaG, hm, withZero_exp_mul]
    congr 1
    ring
  have h2 : Valued.v (z ^ (Fintype.card F))
      = WithZero.exp (m * ((Fintype.card F : ℕ) : ℤ)) := by
    rw [map_pow, hm, ← WithZero.exp_nsmul]
    congr 1
    rw [nsmul_eq_mul, mul_comm]
  have hne : Valued.v ((thetaG F) * z) ≠ Valued.v (z ^ (Fintype.card F)) := by
    rw [h1, h2]
    intro h
    rw [WithZero.exp_inj] at h
    have hq : (1 : ℤ) ≤ ((Fintype.card F : ℕ) : ℤ) := by
      have := two_le_card F
      exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) this)
    nlinarith
  rw [Valuation.map_add_of_distinct_val (v := (Valued.v : Valuation (LaurentSeries F)
    (WithZero (Multiplicative ℤ)))) hne, h1, h2]
  refine max_eq_left ?_
  rw [WithZero.exp_le_exp]
  have hq : (1 : ℤ) ≤ ((Fintype.card F : ℕ) : ℤ) := by
    have := two_le_card F
    exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) this)
  nlinarith

/-- **`C_θ` 下的对数展开**：`log_C(θz+z^q) = Σ_n θ^{q^n}z^{q^n}/L_n + log_C(z^q)`。 -/
theorem logCarlitzEval_theta_add_pow_eq (p f : ℕ) [Fact p.Prime] [CharP F p]
    (hcard : Fintype.card F = p ^ f) {z : LaurentSeries F} {m : ℤ}
    (hm : Valued.v z = (WithZero.exp m : WithZero (Multiplicative ℤ)))
    (hm0 : m ≤ 0) :
    logCarlitzEval F ((thetaG F) * z + z ^ (Fintype.card F))
      = (∑' n : ℕ, (thetaG F) ^ (Fintype.card F ^ n) * z ^ (Fintype.card F ^ n)
          * (carlitzLGen F n)⁻¹)
        + logCarlitzEval F (z ^ Fintype.card F) := by
  have hvθz : Valued.v ((thetaG F) * z) = WithZero.exp (m + 1) := by
    rw [Valuation.map_mul, v_thetaG, hm, withZero_exp_mul]
    congr 1
    ring
  have hvzq : Valued.v (z ^ Fintype.card F)
      = WithZero.exp (m * ((Fintype.card F : ℕ) : ℤ)) := by
    rw [map_pow, hm, ← WithZero.exp_nsmul]
    congr 1
    rw [nsmul_eq_mul, mul_comm]
  have hm1 : m + 1 ≤ 1 := by linarith
  have hmq1 : m * ((Fintype.card F : ℕ) : ℤ) ≤ 1 := by
    have hq : (0 : ℤ) ≤ ((Fintype.card F : ℕ) : ℤ) := by positivity
    nlinarith
  have hsumA : Summable (fun n : ℕ =>
      ((thetaG F) * z) ^ (Fintype.card F ^ n) * (carlitzLGen F n)⁻¹) :=
    summable_logCarlitzEval F hvθz hm1
  have hsumZq : Summable (fun n : ℕ =>
      (z ^ Fintype.card F) ^ (Fintype.card F ^ n) * (carlitzLGen F n)⁻¹) :=
    summable_logCarlitzEval F hvzq hmq1
  have hsumG : Summable (fun n : ℕ =>
      (thetaG F) ^ (Fintype.card F ^ n) * z ^ (Fintype.card F ^ n)
        * (carlitzLGen F n)⁻¹) := by
    refine hsumA.congr fun n => ?_
    rw [mul_pow]
  unfold logCarlitzEval
  have hfun : (fun n : ℕ => ((thetaG F) * z + z ^ Fintype.card F) ^ (Fintype.card F ^ n)
        * (carlitzLGen F n)⁻¹)
      = (fun n : ℕ => (thetaG F) ^ (Fintype.card F ^ n) * z ^ (Fintype.card F ^ n)
            * (carlitzLGen F n)⁻¹
          + (z ^ Fintype.card F) ^ (Fintype.card F ^ n) * (carlitzLGen F n)⁻¹) := by
    funext n
    have hq : (Fintype.card F) ^ n = p ^ (f * n) := by
      rw [hcard, ← pow_mul]
    rw [hq, add_pow_char_pow, mul_pow]
    ring
  rw [hfun, Summable.tsum_add hsumG hsumZq]

/-- **对数函数方程（求值层）**：`log_C(θz + z^q) = θ·log_C(z)`（`v(z) = exp m`，`m ≤ 0`）。 -/
theorem logCarlitzEval_theta_mul_add_pow (p f : ℕ) [Fact p.Prime] [CharP F p]
    (hcard : Fintype.card F = p ^ f) {z : LaurentSeries F} {m : ℤ}
    (hz : z ≠ 0) (hm : Valued.v z = (WithZero.exp m : WithZero (Multiplicative ℤ)))
    (hm0 : m ≤ 0) :
    logCarlitzEval F ((thetaG F) * z + z ^ (Fintype.card F))
      = thetaG F * logCarlitzEval F z := by
  have hvzq : Valued.v (z ^ Fintype.card F)
      = WithZero.exp (m * ((Fintype.card F : ℕ) : ℤ)) := by
    rw [map_pow, hm, ← WithZero.exp_nsmul]
    congr 1
    rw [nsmul_eq_mul, mul_comm]
  have hm1 : m + 1 ≤ 1 := by linarith
  have hmq1 : m * ((Fintype.card F : ℕ) : ℤ) ≤ 1 := by
    have hq : (0 : ℤ) ≤ ((Fintype.card F : ℕ) : ℤ) := by positivity
    nlinarith
  have hsumZ : Summable (fun n : ℕ => z ^ (Fintype.card F ^ n) * (carlitzLGen F n)⁻¹) :=
    summable_logCarlitzEval F hm (by linarith)
  have hsumZq : Summable (fun n : ℕ =>
      (z ^ Fintype.card F) ^ (Fintype.card F ^ n) * (carlitzLGen F n)⁻¹) :=
    summable_logCarlitzEval F hvzq hmq1
  have hvθz : Valued.v ((thetaG F) * z) = WithZero.exp (m + 1) := by
    rw [Valuation.map_mul, v_thetaG, hm, withZero_exp_mul]
    congr 1
    ring
  have hsumA : Summable (fun n : ℕ =>
      ((thetaG F) * z) ^ (Fintype.card F ^ n) * (carlitzLGen F n)⁻¹) :=
    summable_logCarlitzEval F hvθz hm1
  have hsumG : Summable (fun n : ℕ =>
      (thetaG F) ^ (Fintype.card F ^ n) * z ^ (Fintype.card F ^ n)
        * (carlitzLGen F n)⁻¹) := by
    refine hsumA.congr fun n => ?_
    rw [mul_pow]
  -- 展开
  rw [logCarlitzEval_theta_add_pow_eq F p f hcard hm hm0]
  -- 左因子移位
  have hsplitG : (∑' n : ℕ, (thetaG F) ^ (Fintype.card F ^ n) * z ^ (Fintype.card F ^ n)
        * (carlitzLGen F n)⁻¹)
      = thetaG F * z + ∑' n : ℕ, (thetaG F) ^ (Fintype.card F ^ (n + 1))
          * z ^ (Fintype.card F ^ (n + 1)) * (carlitzLGen F (n + 1))⁻¹ := by
    rw [Summable.tsum_eq_zero_add hsumG]
    congr 1
    simp
  -- `log_C(z^q)` 的展开
  have hsplitZq : logCarlitzEval F (z ^ Fintype.card F)
      = ∑' n : ℕ, (thetaG F - (thetaG F) ^ (Fintype.card F ^ (n + 1)))
          * z ^ (Fintype.card F ^ (n + 1)) * (carlitzLGen F (n + 1))⁻¹ := by
    unfold logCarlitzEval
    refine tsum_congr fun n => ?_
    rw [pow_pow_card_pow, carlitzLGen_succ F n]
    have h1 : (thetaG F) - (thetaG F) ^ (Fintype.card F ^ (n + 1)) ≠ 0 :=
      thetaG_sub_pow_ne_zero F n
    have h2 : carlitzLGen F n ≠ 0 := carlitzLGen_ne_zero F n
    field_simp
  -- 右端
  have hR : thetaG F * logCarlitzEval F z
      = thetaG F * z + ∑' n : ℕ, thetaG F * (z ^ (Fintype.card F ^ (n + 1))
          * (carlitzLGen F (n + 1))⁻¹) := by
    unfold logCarlitzEval
    rw [Summable.tsum_eq_zero_add hsumZ, mul_add, tsum_mul_left]
    congr 1
    simp
  rw [hsplitG, hsplitZq, hR]
  -- 合并：`S1 + S2 = S3`
  have hS1sum : Summable (fun n : ℕ => (thetaG F) ^ (Fintype.card F ^ (n + 1))
      * z ^ (Fintype.card F ^ (n + 1)) * (carlitzLGen F (n + 1))⁻¹) :=
    (summable_nat_add_iff 1).mpr hsumG
  have hS2sum : Summable (fun n : ℕ =>
      (thetaG F - (thetaG F) ^ (Fintype.card F ^ (n + 1)))
        * z ^ (Fintype.card F ^ (n + 1)) * (carlitzLGen F (n + 1))⁻¹) := by
    refine hsumZq.congr fun n => ?_
    rw [pow_pow_card_pow, carlitzLGen_succ F n]
    have h1 : (thetaG F) - (thetaG F) ^ (Fintype.card F ^ (n + 1)) ≠ 0 :=
      thetaG_sub_pow_ne_zero F n
    have h2 : carlitzLGen F n ≠ 0 := carlitzLGen_ne_zero F n
    field_simp
  have hS12 : (∑' n : ℕ, (thetaG F) ^ (Fintype.card F ^ (n + 1))
        * z ^ (Fintype.card F ^ (n + 1)) * (carlitzLGen F (n + 1))⁻¹)
      + (∑' n : ℕ, (thetaG F - (thetaG F) ^ (Fintype.card F ^ (n + 1)))
          * z ^ (Fintype.card F ^ (n + 1)) * (carlitzLGen F (n + 1))⁻¹)
      = ∑' n : ℕ, thetaG F * (z ^ (Fintype.card F ^ (n + 1))
          * (carlitzLGen F (n + 1))⁻¹) := by
    rw [← Summable.tsum_add hS1sum hS2sum]
    congr 1
    funext n
    have hL : (thetaG F) ^ (Fintype.card F ^ (n + 1))
        + ((thetaG F) - (thetaG F) ^ (Fintype.card F ^ (n + 1))) = thetaG F := by ring
    calc (thetaG F) ^ (Fintype.card F ^ (n + 1)) * z ^ (Fintype.card F ^ (n + 1))
            * (carlitzLGen F (n + 1))⁻¹
          + (thetaG F - (thetaG F) ^ (Fintype.card F ^ (n + 1)))
            * z ^ (Fintype.card F ^ (n + 1)) * (carlitzLGen F (n + 1))⁻¹
        = ((thetaG F) ^ (Fintype.card F ^ (n + 1))
            + ((thetaG F) - (thetaG F) ^ (Fintype.card F ^ (n + 1))))
            * (z ^ (Fintype.card F ^ (n + 1)) * (carlitzLGen F (n + 1))⁻¹) := by ring
      _ = thetaG F * (z ^ (Fintype.card F ^ (n + 1))
            * (carlitzLGen F (n + 1))⁻¹) := by rw [hL]
  calc thetaG F * z + (∑' n : ℕ, (thetaG F) ^ (Fintype.card F ^ (n + 1))
        * z ^ (Fintype.card F ^ (n + 1)) * (carlitzLGen F (n + 1))⁻¹)
      + (∑' n : ℕ, (thetaG F - (thetaG F) ^ (Fintype.card F ^ (n + 1)))
          * z ^ (Fintype.card F ^ (n + 1)) * (carlitzLGen F (n + 1))⁻¹)
      = thetaG F * z + ∑' n : ℕ, thetaG F * (z ^ (Fintype.card F ^ (n + 1))
          * (carlitzLGen F (n + 1))⁻¹) := by
        rw [add_assoc, hS12]
    _ = thetaG F * z + ∑' n : ℕ, thetaG F * (z ^ (Fintype.card F ^ (n + 1))
          * (carlitzLGen F (n + 1))⁻¹) := rfl

end OmegaGen
end Positive
end FormalDerivativeSchanuel
