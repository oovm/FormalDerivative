import FormalDerivativeSchanuel.Positive.CarlitzEvalGenFuncEq
import FormalDerivativeSchanuel.Positive.OmegaSeriesGen

/-!
# 一般有限域上的 Carlitz 对数级数（25 号 · 下一层·对数）

Carlitz 对数是 Carlitz 指数 `e_C` 的复合逆，其级数为

`log_C(z) = Σ_n z^{q^n} / L_n`，`L_0 = 1`，`L_{n+1} = (θ^{q^{n+1}} − θ)·L_n`。

本块交付：

* 分母赋值 `v(L_n) = exp(Σ_{i=1}^{n} q^i)`（几何和 `geomSum`）；
* 几何和闭式 `(q−1)·Σ_{i=1}^n q^i = q^{n+1} − q`；
* **收敛域**：`v(z) = exp m` 且 `m ≤ 1` 时级数收敛
  （指数 `m·q^n − Σ_{i≤n}q^i ≈ (m − q/(q−1))·q^n → −∞`）；
* 定义 `logCarlitzEval`。

这是蓝图「下一层：Carlitz 对数代数独立性」的起点（q=2 情形见后续块）。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace OmegaGen

open Filter
open scoped Topology WithZeroTopology

variable (F : Type*) [Field F] [Fintype F]

/-! ## 对数分母 -/

/-- Carlitz 对数分母：`L_0 = 1`，`L_{n+1} = (θ − θ^{q^{n+1}})·L_n`
（标准符号约定，使 `log_C(θz+z^q) = θ·log_C z` 成立）。 -/
noncomputable def carlitzLGen : ℕ → LaurentSeries F
  | 0 => 1
  | n + 1 => (thetaG F - (thetaG F) ^ (Fintype.card F ^ (n + 1))) * carlitzLGen n

@[simp]
theorem carlitzLGen_zero : carlitzLGen F 0 = 1 := rfl

theorem carlitzLGen_succ (n : ℕ) :
    carlitzLGen F (n + 1)
      = (thetaG F - (thetaG F) ^ (Fintype.card F ^ (n + 1))) * carlitzLGen F n := rfl

/-- **分母赋值**：`v(L_n) = exp(Σ_{i=1}^{n} q^i)`。 -/
theorem v_carlitzLGen (n : ℕ) :
    Valued.v (carlitzLGen F n) = WithZero.exp (((geomSum F n : ℕ) : ℤ)) := by
  induction n with
  | zero =>
      rw [carlitzLGen_zero, Valuation.map_one]
      simp [geomSum]
  | succ n ih =>
      rw [carlitzLGen_succ, map_mul, ih,
        show (thetaG F) - (thetaG F) ^ (Fintype.card F ^ (n + 1))
            = -((thetaG F) ^ (Fintype.card F ^ (n + 1)) - thetaG F) by ring,
        Valuation.map_neg, v_thetaG_pow_sub_theta F (n + 1) (by omega),
        withZero_exp_mul, geomSum_succ]
      congr 1
      push_cast
      ring

/-- 分母非零。 -/
theorem carlitzLGen_ne_zero (n : ℕ) : carlitzLGen F n ≠ 0 := by
  intro h
  have hv := v_carlitzLGen F n
  rw [h, map_zero] at hv
  exact (ne_of_gt (WithZero.exp_pos (a := (((geomSum F n : ℕ) : ℤ))))) hv.symm

/-- 线性因子非零：`θ − θ^{q^{n+1}} ≠ 0`。 -/
theorem thetaG_sub_pow_ne_zero (n : ℕ) :
    (thetaG F) - (thetaG F) ^ (Fintype.card F ^ (n + 1)) ≠ 0 := by
  intro h
  have hv := v_thetaG_pow_sub_theta F (n + 1) (by omega)
  rw [show (thetaG F) ^ (Fintype.card F ^ (n + 1)) - thetaG F
      = -((thetaG F) - (thetaG F) ^ (Fintype.card F ^ (n + 1))) by ring, h,
    Valuation.map_neg, map_zero] at hv
  exact (ne_of_gt (WithZero.exp_pos (a := (((Fintype.card F ^ (n + 1) : ℕ) : ℤ))))) hv.symm

/-- **对数函数方程的系数恒等式**：
`θ^{q^k}/L_k + 1/L_{k−1} = θ/L_k`（`k ≥ 1`），即 `log_C(θz+z^q)` 的 `q^k` 系数。 -/
theorem logFunctionalCoeff {k : ℕ} (hk : 1 ≤ k) :
    (thetaG F) ^ (Fintype.card F ^ k) * (carlitzLGen F k)⁻¹
        + (carlitzLGen F (k - 1))⁻¹
      = thetaG F * (carlitzLGen F k)⁻¹ := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [carlitzLGen_succ F k', Nat.succ_sub_one]
  have h1 : (thetaG F) - (thetaG F) ^ (Fintype.card F ^ (k' + 1)) ≠ 0 :=
    thetaG_sub_pow_ne_zero F k'
  have h2 : carlitzLGen F k' ≠ 0 := carlitzLGen_ne_zero F k'
  field_simp
  ring

/-- **几何和闭式**：`(q−1)·Σ_{i=1}^{n} q^i = q^{n+1} − q`。 -/
theorem geomSum_eq_geom (n : ℕ) :
    (((Fintype.card F - 1 : ℕ)) : ℤ) * ((geomSum F n : ℕ) : ℤ)
      = (((Fintype.card F : ℕ)) : ℤ) ^ (n + 1) - ((Fintype.card F : ℕ) : ℤ) := by
  have hq1 : (((Fintype.card F - 1 : ℕ)) : ℤ) = (((Fintype.card F : ℕ)) : ℤ) - 1 := by
    rw [Nat.cast_sub (by have := two_le_card F; omega : 1 ≤ Fintype.card F)]
    push_cast
    ring
  induction n with
  | zero => simp [geomSum]
  | succ n ih =>
      rw [geomSum_succ, Nat.cast_add, Nat.cast_pow, mul_add, ih, hq1]
      have hp : (((Fintype.card F : ℕ)) : ℤ) ^ (n + 1 + 1)
          = (((Fintype.card F : ℕ)) : ℤ) ^ (n + 1) * (((Fintype.card F : ℕ)) : ℤ) :=
        pow_succ _ (n + 1)
      rw [hp]
      ring

/-! ## 增长引理 -/

/-- 常数最终小于 `q^n`（`q ≥ 2`）。 -/
theorem eventually_const_lt_card_pow (C : ℤ) :
    ∀ᶠ n : ℕ in atTop, C < (((Fintype.card F : ℕ)) : ℤ) ^ n := by
  refine Filter.eventually_atTop.mpr ⟨C.toNat + 1, fun n hn => ?_⟩
  have h2 : (2 : ℤ) ^ n ≤ (((Fintype.card F : ℕ)) : ℤ) ^ n := by
    have h : (2 : ℤ) ≤ ((Fintype.card F : ℕ) : ℤ) := by exact_mod_cast two_le_card F
    exact pow_le_pow_left₀ (by norm_num) h n
  have hlt : (n : ℤ) < (2 : ℤ) ^ n := by
    have h := Nat.lt_two_pow_self (n := n)
    have h' : ((n : ℕ) : ℤ) < ((2 ^ n : ℕ) : ℤ) := by exact_mod_cast h
    rwa [Nat.cast_pow] at h'
  have hC : C ≤ (n : ℤ) := by
    have h1 : C ≤ ((C.toNat : ℕ) : ℤ) := by
      by_cases h : 0 ≤ C
      · rw [Int.toNat_of_nonneg h]
      · rw [Int.toNat_of_nonpos (le_of_lt (lt_of_not_ge h))]
        omega
    have h2' : ((C.toNat : ℕ) : ℤ) + 1 ≤ (n : ℤ) := by exact_mod_cast hn
    linarith
  linarith

/-- **对数级数指数的衰减**：`v(z) = exp m` 且 `m ≤ 1` 时
`m·q^n − Σ_{i≤n} q^i < K` 最终成立。 -/
theorem eventually_log_exponent_lt (m : ℤ) (hm : m ≤ 1) (K : ℤ) :
    ∀ᶠ n : ℕ in atTop,
      m * (((Fintype.card F : ℕ)) : ℤ) ^ n - ((geomSum F n : ℕ) : ℤ) < K := by
  have hQ2 : 2 ≤ Fintype.card F := two_le_card F
  have hQ1 : (1 : ℤ) < (((Fintype.card F : ℕ)) : ℤ) := by
    have : (2 : ℤ) ≤ ((Fintype.card F : ℕ) : ℤ) := by exact_mod_cast hQ2
    linarith
  have hpos : (0 : ℤ) < (((Fintype.card F - 1 : ℕ)) : ℤ) := by
    have : 1 ≤ Fintype.card F - 1 := by omega
    exact_mod_cast this
  -- 选 `n` 使 `q^n > q − (q−1)K`
  have hev : ∀ᶠ n : ℕ in atTop,
      (((Fintype.card F : ℕ)) : ℤ) - (((Fintype.card F - 1 : ℕ)) : ℤ) * K
        < (((Fintype.card F : ℕ)) : ℤ) ^ n :=
    eventually_const_lt_card_pow F _
  filter_upwards [hev] with n hn
  -- `(q−1)(m·q^n − geomSum n) = (m(q−1) − q)·q^n + q ≤ −q^n + q`
  have hg := geomSum_eq_geom F n
  have hA : m * (((Fintype.card F - 1 : ℕ)) : ℤ) - ((Fintype.card F : ℕ) : ℤ) ≤ -1 := by
    have hq1nonneg : (0 : ℤ) ≤ (((Fintype.card F - 1 : ℕ)) : ℤ) := by positivity
    have hmulq : m * (((Fintype.card F - 1 : ℕ)) : ℤ)
        ≤ 1 * (((Fintype.card F - 1 : ℕ)) : ℤ) :=
      mul_le_mul_of_nonneg_right hm hq1nonneg
    have hq1lt : (((Fintype.card F - 1 : ℕ)) : ℤ) + 1
        ≤ (((Fintype.card F : ℕ)) : ℤ) := by
      rw [Nat.cast_sub (by have := two_le_card F; omega : 1 ≤ Fintype.card F)]
      push_cast
      linarith
    nlinarith [hmulq, hq1lt]
  have hmul : (((Fintype.card F - 1 : ℕ)) : ℤ)
      * (m * (((Fintype.card F : ℕ)) : ℤ) ^ n - ((geomSum F n : ℕ) : ℤ))
      ≤ -((((Fintype.card F : ℕ)) : ℤ) ^ n) + (((Fintype.card F : ℕ)) : ℤ) := by
    set A : ℤ := (((Fintype.card F - 1 : ℕ)) : ℤ) with hAdef
    have hqA : (((Fintype.card F : ℕ)) : ℤ) = A + 1 := by
      rw [hAdef]
      push_cast [Nat.cast_sub (by have := two_le_card F; omega : 1 ≤ Fintype.card F)]
      ring
    rw [hAdef] at hA
    rw [hqA] at hg ⊢
    have hpow : (A + 1) ^ (n + 1) = (A + 1) ^ n * (A + 1) := pow_succ _ n
    rw [hpow] at hg
    have hA' : m * A - (A + 1) ≤ -1 := by
      have : (((Fintype.card F : ℕ)) : ℤ) = A + 1 := hqA
      linarith
    have hposPow : (0 : ℤ) < (A + 1) ^ n := by positivity
    nlinarith [hg, hA', hposPow]
  have hbound : (((Fintype.card F - 1 : ℕ)) : ℤ)
      * (m * (((Fintype.card F : ℕ)) : ℤ) ^ n - ((geomSum F n : ℕ) : ℤ))
      < (((Fintype.card F - 1 : ℕ)) : ℤ) * K := by
    nlinarith
  exact lt_of_mul_lt_mul_left hbound (le_of_lt hpos)

/-! ## 对数级数的可和性 -/

/-- **可和性**：`v(z) = exp m`、`m ≤ 1` 时 `Σ_n z^{q^n}/L_n` 可和。 -/
theorem summable_logCarlitzEval {z : LaurentSeries F} {m : ℤ}
    (hm : Valued.v z = (WithZero.exp m : WithZero (Multiplicative ℤ))) (hm1 : m ≤ 1) :
    Summable (fun n : ℕ => z ^ (Fintype.card F ^ n) * (carlitzLGen F n)⁻¹) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop]
  apply Omega.tendsto_zero_of_valuation_tendsto
  rw [(WithZeroTopology.hasBasis_nhds_zero
    (Γ₀ := WithZero (Multiplicative ℤ))).tendsto_right_iff]
  intro g hg
  obtain ⟨K, hK⟩ : ∃ K : ℤ, g = (WithZero.exp K : WithZero (Multiplicative ℤ)) :=
    ⟨WithZero.log g, (WithZero.exp_log hg).symm⟩
  have hev := eventually_log_exponent_lt F m hm1 K
  filter_upwards [hev] with n hn
  rw [hK, Set.mem_Iio, Valuation.map_mul, map_pow, map_inv₀, hm, v_carlitzLGen,
    ← WithZero.exp_nsmul, ← WithZero.exp_neg, withZero_exp_mul, WithZero.exp_lt_exp]
  rw [nsmul_eq_mul, Nat.cast_pow] at ⊢
  linarith

/-! ## 对数级数的幂级数形式与函数方程（系数层） -/

/-- **Carlitz 对数的幂级数形式**：`log_C(X) = Σ_k X^{q^k}/L_k`。 -/
noncomputable def logCarlitzSeries : PowerSeries (LaurentSeries F) := by
  classical
  exact PowerSeries.mk fun n =>
    if h : ∃ k, n = Fintype.card F ^ k then
      (carlitzLGen F (Nat.log (Fintype.card F) n))⁻¹ else 0

/-- 幂次项系数：`[X^{q^k}] log_C = L_k⁻¹`。 -/
theorem coeff_logCarlitzSeries_pow (k : ℕ) :
    PowerSeries.coeff (Fintype.card F ^ k) (logCarlitzSeries F)
      = (carlitzLGen F k)⁻¹ := by
  classical
  rw [logCarlitzSeries, PowerSeries.coeff_mk, dif_pos ⟨k, rfl⟩,
    Nat.log_pow (by have := two_le_card F; omega : 1 < Fintype.card F) k]

/-- 非幂次项系数为零。 -/
theorem coeff_logCarlitzSeries_not_pow (n : ℕ)
    (hn : ∀ k, n ≠ Fintype.card F ^ k) :
    PowerSeries.coeff n (logCarlitzSeries F) = 0 := by
  classical
  rw [logCarlitzSeries, PowerSeries.coeff_mk, dif_neg (fun ⟨k, hk⟩ => hn k hk)]

/-- 常数项为零（`log_C(0) = 0`）。 -/
theorem coeff_logCarlitzSeries_zero :
    PowerSeries.coeff 0 (logCarlitzSeries F) = 0 :=
  coeff_logCarlitzSeries_not_pow F 0 fun k hk => by
    have hpos : 0 < Fintype.card F ^ k :=
      pow_pos (by have := two_le_card F; omega) k
    omega

/-- 一次项系数为 `1`（归一化 `log_C'(0) = 1`）。 -/
theorem coeff_logCarlitzSeries_one :
    PowerSeries.coeff 1 (logCarlitzSeries F) = 1 := by
  rw [show (1 : ℕ) = Fintype.card F ^ 0 from (pow_zero _).symm,
    coeff_logCarlitzSeries_pow, carlitzLGen_zero, inv_one]

/-- `θ·log_C` 在 `q^k` 处的系数：`θ/L_k`。 -/
theorem coeff_theta_mul_log_pow (k : ℕ) :
    PowerSeries.coeff (Fintype.card F ^ k)
      (PowerSeries.C (thetaG F) * logCarlitzSeries F)
      = thetaG F * (carlitzLGen F k)⁻¹ := by
  rw [PowerSeries.coeff_C_mul, coeff_logCarlitzSeries_pow]

/-- **对数函数方程（系数层）**：`q^k` 次项上
`θ^{q^k}/L_k + 1/L_{k−1} = θ/L_k`（`k ≥ 1`）。 -/
theorem logFunctionalCoeff_series {k : ℕ} (hk : 1 ≤ k) :
    PowerSeries.coeff (Fintype.card F ^ k)
        (PowerSeries.C (thetaG F) * logCarlitzSeries F)
      = (thetaG F) ^ (Fintype.card F ^ k) * (carlitzLGen F k)⁻¹
        + (carlitzLGen F (k - 1))⁻¹ := by
  rw [coeff_theta_mul_log_pow, logFunctionalCoeff F hk]

/-- **Carlitz 对数在 `z` 处的值**（一般 `q`）：`log_C(z) = Σ_n z^{q^n}/L_n`。 -/
noncomputable def logCarlitzEval (z : LaurentSeries F) : LaurentSeries F :=
  ∑' n : ℕ, z ^ (Fintype.card F ^ n) * (carlitzLGen F n)⁻¹

end OmegaGen
end Positive
end FormalDerivativeSchanuel
