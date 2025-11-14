import FormalDerivativeSchanuel.Positive.OmegaCarlitz
import FormalDerivativeSchanuel.Positive.OmegaValueEval
import FormalDerivativeSchanuel.Positive.CarlitzPeriod

/-!
# Carlitz 指数在 `k∞` 上的求值语义（25 号 · 第 3 步·周期识别，q = 2）

* `v(θ^{2^m} − θ) = exp(2^m)`（`m ≥ 1`），由 `v(θ^{2^m}) ≠ v(θ)` 与
  `Valuation.map_add_of_distinct_val`（取 `max`）得到；
* **分母赋值**：`v(D_n) = exp(n·2^n)`（归纳，`D_{n+1} = (θ^{2^{n+1}}−θ)·D_n²`）；
* **求值**：`e_C(z) := Σ_i z^{2^i}/D_i = Σ_i D_i⁻¹·z^{2^i}`。由
  `v(D_i⁻¹z^{2^i}) = exp((m−i)2^i) → 0`（`v z = exp m`），该 `tsum` 对一切
  `z ∈ k∞` 收敛；
* 登记**周期识别**目标 `PeriodIdentification : e_C(carlitzPeriod) = 0`
  （经典 Carlitz 定理：`1/Ω(θ)` 是 `e_C` 的周期；完整证明需 `e_C` 在周期格
  `F₂[θ]·π̃` 上的乘积展开，作为后续逻辑块的目标陈述登记）。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace Omega

open Filter
open scoped Topology WithZeroTopology

/-! ## 分母与因子的赋值 -/

/-- **线性因子赋值**：`v(θ^{2^m} − θ) = exp(2^m)`（`m ≥ 1`）。 -/
theorem v_thetaInf_pow_sub_theta (m : ℕ) (hm : 1 ≤ m) :
    Valued.v (thetaInf ^ (2 ^ m) - thetaInf) = WithZero.exp ((2 ^ m : ℕ) : ℤ) := by
  have hcast : ((2 ^ m : ℕ) : ℤ) = (2 : ℤ) ^ m := by push_cast; ring
  have hge : (2 : ℤ) ≤ (2 : ℤ) ^ m := by
    have h := pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2) hm
    norm_num at h
    exact h
  have hne : Valued.v (thetaInf ^ (2 ^ m)) ≠ Valued.v (-thetaInf) := by
    rw [v_thetaInf_pow, Valuation.map_neg, v_thetaInf, hcast]
    intro h
    rw [WithZero.exp_inj] at h
    linarith
  rw [sub_eq_add_neg,
    Valuation.map_add_of_distinct_val
      (v := (Valued.v : Valuation KInf (WithZero (Multiplicative ℤ)))) hne,
    v_thetaInf_pow, Valuation.map_neg, v_thetaInf]
  rw [max_eq_left (WithZero.exp_le_exp.mpr (by rw [hcast]; linarith))]

/-- **分母赋值**：`v(carlitzD θ n) = exp(n·2^n)`。 -/
theorem v_carlitzD (n : ℕ) :
    Valued.v (Carlitz.carlitzD thetaInf n)
      = WithZero.exp ((n : ℤ) * ((2 ^ n : ℕ) : ℤ)) := by
  induction n with
  | zero =>
      rw [Carlitz.carlitzD_zero, Valuation.map_one]
      norm_num
  | succ n ih =>
      rw [Carlitz.carlitzD_succ, map_mul, map_pow, ih,
        v_thetaInf_pow_sub_theta (n + 1) (by omega)]
      rw [pow_two, withZero_exp_mul, withZero_exp_mul]
      congr 1
      push_cast
      rw [pow_succ]
      ring

/-- 分母非零（`θ∞` 处无条件）。 -/
theorem inv_carlitzD_ne_zero (n : ℕ) :
    (Carlitz.carlitzD thetaInf n)⁻¹ ≠ 0 :=
  inv_ne_zero (carlitzD_thetaInf_ne_zero n)

/-! ## 求值定义与收敛性 -/

/-- **Carlitz 指数在 `z` 处的值**：`e_C(z) = Σ_i z^{2^i}/D_i`。 -/
noncomputable def expCarlitzEval (z : KInf) : KInf :=
  ∑' n : ℕ, (Carlitz.carlitzD thetaInf n)⁻¹ * z ^ (2 ^ n)

/-- **逐项赋值**：`v(D_n⁻¹·z^{2^n}) = exp((m−n)·2^n)`（`v z = exp m`，`z ≠ 0`）。 -/
theorem v_expCarlitzEval_term {z : KInf} (hz : z ≠ 0) {m : ℤ}
    (hm : Valued.v z = WithZero.exp m) (n : ℕ) :
    Valued.v ((Carlitz.carlitzD thetaInf n)⁻¹ * z ^ (2 ^ n))
      = WithZero.exp ((m - (n : ℤ)) * ((2 ^ n : ℕ) : ℤ)) := by
  have hzpow : z ^ (2 ^ n) ≠ 0 := pow_ne_zero _ hz
  rw [Valuation.map_mul, map_inv₀, map_pow, hm, v_carlitzD]
  rw [← WithZero.exp_neg, ← WithZero.exp_nsmul, withZero_exp_mul]
  congr 1
  rw [nsmul_eq_mul]
  ring

/-- **可和性**：对一切 `z ∈ k∞`，`Σ_n D_n⁻¹·z^{2^n}` 可和。 -/
theorem summable_expCarlitzEval (z : KInf) :
    Summable (fun n : ℕ => (Carlitz.carlitzD thetaInf n)⁻¹ * z ^ (2 ^ n)) := by
  rcases eq_or_ne z 0 with rfl | hz
  · have hzero : (fun n : ℕ => (Carlitz.carlitzD thetaInf n)⁻¹ * (0 : KInf) ^ (2 ^ n))
        = fun _ => (0 : KInf) := by
      funext n
      rw [zero_pow (pow_pos (by norm_num : (0:ℕ) < 2) n).ne', mul_zero]
    rw [hzero]
    exact summable_zero
  · obtain ⟨m, hm⟩ : ∃ m : ℤ, Valued.v z = WithZero.exp m :=
      ⟨WithZero.log (Valued.v z),
        (WithZero.exp_log (by
          intro h
          exact hz ((Valuation.zero_iff _).mp h))).symm⟩
    rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop]
    apply tendsto_zero_of_valuation_tendsto
    rw [(WithZeroTopology.hasBasis_nhds_zero
      (Γ₀ := WithZero (Multiplicative ℤ))).tendsto_right_iff]
    intro g hg
    obtain ⟨K, hK⟩ : ∃ K : ℤ, g = WithZero.exp K :=
      ⟨WithZero.log g, (WithZero.exp_log hg).symm⟩
    have hev1 : ∀ᶠ n : ℕ in atTop, m + 1 ≤ (n : ℤ) := by
      by_cases hpos : 0 ≤ m + 1
      · refine Filter.eventually_atTop.mpr ⟨(m + 1).toNat + 1, fun n hn => ?_⟩
        have h1 : ((m + 1).toNat : ℤ) = m + 1 := Int.toNat_of_nonneg hpos
        have h2 : (((m + 1).toNat + 1 : ℕ) : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
        push_cast at h2
        linarith
      · have hneg' : m + 1 < 0 := lt_of_not_ge hpos
        refine Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
        have h1 : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
        linarith
    have hev2 : ∀ᶠ n : ℕ in atTop, -((2 : ℤ) ^ n) < K := by
      have h := eventually_pow_div_dominates 1 0 (le_refl 1) (-K)
      have hone : ∀ᶠ n : ℕ in atTop, 1 ≤ n :=
        Filter.eventually_atTop.mpr ⟨1, fun n hn => hn⟩
      refine (h.and hone).mono ?_
      intro n hh
      obtain ⟨hn, hn1⟩ := hh
      have hpow : (2 : ℤ) ^ (n / 1) = (2 : ℤ) ^ n := by rw [Nat.div_one]
      have h20 : ((2 ^ 0 : ℕ) : ℤ) = 1 := by norm_num
      rw [hpow, h20, mul_one] at hn
      have hn1' : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn1
      linarith
    filter_upwards [hev1, hev2] with n h1 h2
    rw [hK, Set.mem_Iio]
    rw [v_expCarlitzEval_term hz hm n]
    rw [WithZero.exp_lt_exp]
    have hpow_pos : (0 : ℤ) < (2 : ℤ) ^ n := by positivity
    have hcast : ((2 ^ n : ℕ) : ℤ) = (2 : ℤ) ^ n := by push_cast; ring
    rw [hcast]
    have hmul : (m - (n : ℤ)) * (2 : ℤ) ^ n ≤ -((2 : ℤ) ^ n) := by
      have hmle : m - (n : ℤ) ≤ -1 := by
        have : (n : ℤ) ≥ m + 1 := h1
        linarith
      have h := mul_le_mul_of_nonneg_right hmle (le_of_lt hpow_pos)
      simpa [neg_one_mul] using h
    linarith

/-- `e_C(0) = 0`。 -/
theorem expCarlitzEval_zero : expCarlitzEval 0 = 0 := by
  rw [expCarlitzEval]
  have hzero : (fun n : ℕ => (Carlitz.carlitzD thetaInf n)⁻¹ * (0 : KInf) ^ (2 ^ n))
      = fun _ => (0 : KInf) := by
    funext n
    rw [zero_pow (pow_pos (by norm_num : (0:ℕ) < 2) n).ne', mul_zero]
  rw [hzero]
  exact tsum_zero

/-- **`F₂`-线性**：`e_C(z + w) = e_C(z) + e_C(w)`（特征 2 下 `(z+w)^{2^n}=z^{2^n}+w^{2^n}`）。 -/
theorem expCarlitzEval_add (z w : KInf) :
    expCarlitzEval (z + w) = expCarlitzEval z + expCarlitzEval w := by
  unfold expCarlitzEval
  rw [show (fun n : ℕ => (Carlitz.carlitzD thetaInf n)⁻¹ * (z + w) ^ (2 ^ n))
      = (fun n : ℕ => (Carlitz.carlitzD thetaInf n)⁻¹ * z ^ (2 ^ n)
          + (Carlitz.carlitzD thetaInf n)⁻¹ * w ^ (2 ^ n)) from by
    funext n
    rw [add_pow_char_pow]
    ring]
  exact (summable_expCarlitzEval z).tsum_add (summable_expCarlitzEval w)

/-! ## 周期识别（目标陈述） -/

/-- **周期识别**（25 号 · 第 3 步的目标）：`carlitzPeriod = 1/Ω(θ)` 是 Carlitz 指数
`e_C(z) = Σ_i z^{2^i}/D_i` 的零点，即 `π̃` 落在 `e_C` 的核中。

经典证明路线：`e_C` 在周期格 `F₂[θ]·π̃` 上有乘积展开
`e_C(z) = z·∏_{0≠a∈F₂[θ]}(1 − z/(aπ̃))`，其中 `a = 1` 的因子给出 `e_C(π̃)=0`。
本命题作为后续逻辑块的目标登记（非公理）。 -/
def PeriodIdentification : Prop :=
  expCarlitzEval carlitzPeriod = 0

end Omega
end Positive
end FormalDerivativeSchanuel
