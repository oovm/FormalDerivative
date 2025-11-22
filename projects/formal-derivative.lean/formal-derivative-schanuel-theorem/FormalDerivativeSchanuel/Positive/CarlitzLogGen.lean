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

/-- Carlitz 对数分母：`L_0 = 1`，`L_{n+1} = (θ^{q^{n+1}} − θ)·L_n`。 -/
noncomputable def carlitzLGen : ℕ → LaurentSeries F
  | 0 => 1
  | n + 1 => ((thetaG F) ^ (Fintype.card F ^ (n + 1)) - thetaG F) * carlitzLGen n

@[simp]
theorem carlitzLGen_zero : carlitzLGen F 0 = 1 := rfl

theorem carlitzLGen_succ (n : ℕ) :
    carlitzLGen F (n + 1)
      = ((thetaG F) ^ (Fintype.card F ^ (n + 1)) - thetaG F) * carlitzLGen F n := rfl

/-- **分母赋值**：`v(L_n) = exp(Σ_{i=1}^{n} q^i)`。 -/
theorem v_carlitzLGen (n : ℕ) :
    Valued.v (carlitzLGen F n) = WithZero.exp (((geomSum F n : ℕ) : ℤ)) := by
  induction n with
  | zero =>
      rw [carlitzLGen_zero, Valuation.map_one]
      simp [geomSum]
  | succ n ih =>
      rw [carlitzLGen_succ, map_mul, ih, v_thetaG_pow_sub_theta F (n + 1) (by omega),
        withZero_exp_mul, geomSum_succ]
      congr 1
      push_cast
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

/-- **Carlitz 对数在 `z` 处的值**（一般 `q`）：`log_C(z) = Σ_n z^{q^n}/L_n`。 -/
noncomputable def logCarlitzEval (z : LaurentSeries F) : LaurentSeries F :=
  ∑' n : ℕ, z ^ (Fintype.card F ^ n) * (carlitzLGen F n)⁻¹

end OmegaGen
end Positive
end FormalDerivativeSchanuel
