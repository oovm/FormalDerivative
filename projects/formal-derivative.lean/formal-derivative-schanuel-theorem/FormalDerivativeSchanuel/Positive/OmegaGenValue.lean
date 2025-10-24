import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.RingTheory.LaurentSeries
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Topology.Algebra.Valued.WithVal
import Mathlib.Topology.Order.Basic

import FormalDerivativeSchanuel.Positive.OmegaLimit

/-!
# 任意有限域上的 Ω(θ) 与周期对象（25 号 · 「验收按所有 q」）

取任意有限域 `F`，`q := Fintype.card F`（对 `F = GaloisField p f` 即 `q = p^f`，
覆盖全部素数幂，含 `q = 2`）。在 `k∞ = F((u)) = LaurentSeries F`、`u = 1/θ` 上定义

`ω_N = ∏_{i=1}^{N} (1 − θ·u^{q^i})`。

每个因子的赋值为 `1`，故 `v(ω_N) = 1`；差

`ω_{N+1} − ω_N = −ω_N·θ·u^{q^{N+1}}`

的赋值为 `exp(1 − q^{N+1}) → 0`（因 `q ≥ 2`）。于是 `ω_N` 是 Cauchy 序列，
`k∞` 完备给出极限 `Ω(θ) := lim ω_N`，且 `v(Ω(θ)) = 1`，故 `Ω(θ) ≠ 0`。

周期对象取未归一化形式 `Ω(θ)⁻¹`。归一化常数 `(−θ)^{−q/(q−1)}` 落在 `C∞` 而非 `k∞`
（`q` 为奇数时 `−1` 在 `F_q` 中无 `(q−1)` 次根），但它 algebraic over `k`，
故 `π̃` 与 `Ω(θ)⁻¹` 在 `k` 上的超越性等价；点值层先交付后者。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace OmegaGen

open HahnSeries LaurentSeries Multiplicative
open Filter
open scoped Topology WithZeroTopology

variable (F : Type*) [Field F] [Fintype F]

/-- `u = 1/θ`：单项 `single 1 1`。 -/
noncomputable def uG : LaurentSeries F := single (1 : ℤ) 1

/-- `θ = u⁻¹`。 -/
noncomputable def thetaG : LaurentSeries F := (uG F)⁻¹

/-- `q = #F ≥ 2`。 -/
theorem two_le_card : 2 ≤ Fintype.card F := by
  have h := Fintype.one_lt_card (α := F)
  omega

/-- `u^n = single n 1`。 -/
theorem uG_pow (n : ℕ) : (uG F) ^ n = single (n : ℤ) 1 := by
  induction n with
  | zero => simp [uG]
  | succ n ih =>
      rw [pow_succ, ih, uG, single_mul_single]
      simp

/-- `θ = single (−1) 1`。 -/
theorem thetaG_eq_single : thetaG F = single (-1 : ℤ) 1 := by
  unfold thetaG uG
  rw [inv_single]
  simp

theorem uG_ne_zero : uG F ≠ 0 := single_ne_zero one_ne_zero

theorem thetaG_ne_zero : thetaG F ≠ 0 := inv_ne_zero (uG_ne_zero F)

/-- `θ·u = 1`。 -/
@[simp]
theorem thetaG_mul_uG : thetaG F * uG F = 1 := by
  rw [thetaG, inv_mul_cancel₀ (uG_ne_zero F)]

/-- `v(u^n) = exp(−n)`。 -/
theorem v_uG_pow (n : ℕ) :
    Valued.v ((uG F) ^ n) = WithZero.exp (-(n : ℤ)) := by
  rw [uG_pow, LaurentSeries.valuation_single_zpow]

/-- `v(θ) = exp 1`。 -/
theorem v_thetaG : Valued.v (thetaG F) = WithZero.exp (1 : ℤ) := by
  rw [thetaG_eq_single, LaurentSeries.valuation_single_zpow]
  simp

/-! ## 部分乘积与赋值不变量 -/

/-- `θ·u^m = u^{m−1}`（`m ≥ 1`）。 -/
theorem thetaG_mul_uG_pow (m : ℕ) (hm : 1 ≤ m) :
    thetaG F * (uG F) ^ m = (uG F) ^ (m - 1) := by
  have hpow : (uG F) ^ m = (uG F) ^ (m - 1) * (uG F) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega]
    rw [pow_succ]
  rw [hpow, thetaG]
  calc (uG F)⁻¹ * ((uG F) ^ (m - 1) * uG F)
      = (uG F) ^ (m - 1) * ((uG F)⁻¹ * uG F) := by ring
    _ = (uG F) ^ (m - 1) := by rw [inv_mul_cancel₀ (uG_ne_zero F), mul_one]

/-- 每个因子的赋值为 `1`（`m ≥ 2`）。 -/
theorem v_one_sub_theta_mul_uG_pow (m : ℕ) (hm : 2 ≤ m) :
    Valued.v (1 - thetaG F * (uG F) ^ m) = 1 := by
  rw [thetaG_mul_uG_pow F m (by omega)]
  have hlt : Valued.v ((uG F) ^ (m - 1)) < 1 := by
    rw [v_uG_pow, WithZero.exp_lt_one_iff]
    omega
  have hne : Valued.v (1 : LaurentSeries F) ≠
      Valued.v (-((uG F) ^ (m - 1)) : LaurentSeries F) := by
    rw [Valuation.map_one, Valuation.map_neg]
    exact ne_of_gt hlt
  rw [sub_eq_add_neg]
  have hsum := Valuation.map_add_of_distinct_val
    (v := (Valued.v : Valuation (LaurentSeries F) (WithZero (Multiplicative ℤ)))) hne
  rw [hsum, Valuation.map_one, Valuation.map_neg, max_eq_left (le_of_lt hlt)]

/-- 部分乘积 `ω_N = ∏_{i=1}^{N} (1 − θ·u^{q^i})`。 -/
noncomputable def omegaPartG (N : ℕ) : LaurentSeries F :=
  ∏ j ∈ Finset.range N, (1 - thetaG F * (uG F) ^ (Fintype.card F ^ (j + 1)))

/-- **赋值不变量**：`v(ω_N) = 1`。 -/
theorem v_omegaPartG (N : ℕ) : Valued.v (omegaPartG F N) = 1 := by
  induction N with
  | zero => simp [omegaPartG]
  | succ N ih =>
      have hfac : Valued.v (1 - thetaG F * (uG F) ^ (Fintype.card F ^ (N + 1))) = 1 := by
        apply v_one_sub_theta_mul_uG_pow
        have h := one_lt_pow' (a := Fintype.card F) (by have := two_le_card F; omega)
          (by omega : N + 1 ≠ 0)
        omega
      rw [omegaPartG, Finset.prod_range_succ, ← omegaPartG, Valuation.map_mul, hfac, ih,
        mul_one]

/-- 推论：`ω_N ≠ 0`。 -/
theorem omegaPartG_ne_zero (N : ℕ) : omegaPartG F N ≠ 0 := by
  intro h
  have hv := v_omegaPartG F N
  rw [h, map_zero] at hv
  exact zero_ne_one hv

/-! ## 极限 `Ω(θ) = lim ω_N` -/

/-- 差异公式：`ω_{N+1} − ω_N = −ω_N·θ·u^{q^{N+1}}`。 -/
theorem omegaPartG_succ_sub (N : ℕ) :
    omegaPartG F (N + 1) - omegaPartG F N
      = -(omegaPartG F N * thetaG F * (uG F) ^ (Fintype.card F ^ (N + 1))) := by
  rw [omegaPartG, Finset.prod_range_succ, ← omegaPartG]
  ring

/-- `exp` 的乘法律。 -/
theorem withZero_exp_mul (a b : ℤ) :
    WithZero.exp a * WithZero.exp b = WithZero.exp (a + b) := by
  rw [WithZero.exp_eq_coe_ofAdd, WithZero.exp_eq_coe_ofAdd, WithZero.exp_eq_coe_ofAdd,
    ← WithZero.coe_mul, ofAdd_add]

/-- 差异的赋值：`v(ω_{N+1} − ω_N) = exp(1 − q^{N+1})`。 -/
theorem v_omegaPartG_succ_sub (N : ℕ) :
    Valued.v (omegaPartG F (N + 1) - omegaPartG F N)
      = WithZero.exp (1 - (Fintype.card F ^ (N + 1) : ℤ)) := by
  rw [omegaPartG_succ_sub, Valuation.map_neg, Valuation.map_mul, Valuation.map_mul,
    v_omegaPartG, v_thetaG, v_uG_pow]
  rw [one_mul, withZero_exp_mul]
  have harg : (1 : ℤ) + -(↑(Fintype.card F ^ (N + 1)) : ℤ)
      = 1 - (↑(Fintype.card F) : ℤ) ^ (N + 1) := by
    push_cast
    ring
  rw [harg]

/-- `exp(1 − q^{N+1}) → 0`（`q ≥ 2`）。 -/
theorem tendsto_exp_one_sub_card_pow :
    Tendsto (fun N : ℕ => WithZero.exp (1 - (Fintype.card F ^ (N + 1) : ℤ)))
      atTop (𝓝 0) := by
  rw [(WithZeroTopology.hasBasis_nhds_zero
    (Γ₀ := WithZero (Multiplicative ℤ))).tendsto_right_iff]
  intro g hg
  obtain ⟨k, hk⟩ : ∃ k : ℤ, g = WithZero.exp k :=
    ⟨WithZero.log g, (WithZero.exp_log hg).symm⟩
  refine Filter.eventually_atTop.mpr ⟨(-k).toNat, fun N hN => ?_⟩
  rw [hk, Set.mem_Iio, WithZero.exp_lt_exp]
  have hN' : ((-k).toNat : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
  have hq2 : 2 ≤ Fintype.card F := two_le_card F
  have hpow : (2 : ℤ) ^ (N + 1) ≤ (Fintype.card F : ℤ) ^ (N + 1) := by
    exact_mod_cast Nat.pow_le_pow_left hq2 (N + 1)
  have hlt : (N : ℤ) + 1 < (2 : ℤ) ^ (N + 1) := by
    have h := Nat.lt_two_pow_self (n := N + 1)
    have h' : ((N + 1 : ℕ) : ℤ) < ((2 ^ (N + 1) : ℕ) : ℤ) := by exact_mod_cast h
    push_cast at h' ⊢
    exact h'
  have hlt' : (N : ℤ) + 1 < (Fintype.card F : ℤ) ^ (N + 1) := lt_of_lt_of_le hlt hpow
  by_cases hk0 : k < 0
  · have htoNat : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg (by omega)
    omega
  · omega

/-- 差异序列趋于零。 -/
theorem tendsto_omegaPartG_succ_sub :
    Tendsto (fun N => omegaPartG F (N + 1) - omegaPartG F N) atTop (𝓝 0) := by
  apply Omega.tendsto_zero_of_valuation_tendsto
  have hv : (fun N => Valued.v (omegaPartG F (N + 1) - omegaPartG F N))
      = fun N => WithZero.exp (1 - (Fintype.card F ^ (N + 1) : ℤ)) := by
    funext N
    exact v_omegaPartG_succ_sub F N
  rw [hv]
  exact tendsto_exp_one_sub_card_pow F

/-- `ω_N` 是 Cauchy 序列。 -/
theorem cauchySeq_omegaPartG : CauchySeq (omegaPartG F) :=
  Omega.cauchySeq_of_tendsto_sub (tendsto_omegaPartG_succ_sub F)

/-- 极限 `Ω(θ) := lim_N ω_N ∈ k∞`。 -/
noncomputable def omegaAtThetaG : LaurentSeries F :=
  Classical.choose (cauchySeq_tendsto_of_complete (cauchySeq_omegaPartG F))

/-- `ω_N → Ω(θ)`。 -/
theorem tendsto_omegaPartG : Tendsto (omegaPartG F) atTop (𝓝 (omegaAtThetaG F)) :=
  Classical.choose_spec (cauchySeq_tendsto_of_complete (cauchySeq_omegaPartG F))

/-- 极限的赋值：`v(Ω(θ)) = 1`。 -/
theorem v_omegaAtThetaG : Valued.v (omegaAtThetaG F) = 1 := by
  have hv : Tendsto (fun N => Valued.v.restrict (omegaPartG F N)) atTop
      (𝓝 (Valued.v.restrict (omegaAtThetaG F))) :=
    (Valued.continuous_valuation.tendsto (omegaAtThetaG F)).comp (tendsto_omegaPartG F)
  have h1 : Tendsto (fun N => Valued.v.restrict (omegaPartG F N)) atTop (𝓝 1) := by
    have heq : (fun N => Valued.v.restrict (omegaPartG F N)) = fun _ => (1 : _) := by
      funext N
      rw [Valuation.restrict_eq_one_iff]
      exact v_omegaPartG F N
    rw [heq]
    exact tendsto_const_nhds
  have hres : Valued.v.restrict (omegaAtThetaG F) = 1 := tendsto_nhds_unique hv h1
  have h := congrArg MonoidWithZeroHom.ValueGroup₀.embedding hres
  simpa using h

/-- **`Ω(θ) ≠ 0`**。 -/
theorem omegaAtThetaG_ne_zero : omegaAtThetaG F ≠ 0 := by
  intro h
  have hv := v_omegaAtThetaG F
  rw [h, map_zero] at hv
  exact zero_ne_one hv

/-! ## 周期对象 -/

/-- 未归一化的点值 `Ω(θ)`（归一化见文件头说明）。 -/
noncomputable def omegaValueG : LaurentSeries F := omegaAtThetaG F

/-- 周期候选 `Ω(θ)⁻¹`。 -/
noncomputable def carlitzPeriodG : LaurentSeries F := (omegaValueG F)⁻¹

theorem omegaValueG_ne_zero : omegaValueG F ≠ 0 := omegaAtThetaG_ne_zero F

theorem carlitzPeriodG_ne_zero : carlitzPeriodG F ≠ 0 :=
  inv_ne_zero (omegaValueG_ne_zero F)

theorem carlitzPeriodG_mul_omegaValueG : carlitzPeriodG F * omegaValueG F = 1 :=
  inv_mul_cancel₀ (omegaValueG_ne_zero F)

/-- **目标命题**：`Ω(θ)⁻¹` 在 `F(θ)` 上超越。
对 `F = GaloisField p f` 即「所有素数幂 `q`（含 `2`）的 Carlitz 周期在 `F_q(θ)` 上超越」。 -/
def CarlitzPeriodTranscendentalGen : Prop :=
  Transcendental (Algebra.adjoin F {thetaG F}) (carlitzPeriodG F)

end OmegaGen
end Positive
end FormalDerivativeSchanuel
