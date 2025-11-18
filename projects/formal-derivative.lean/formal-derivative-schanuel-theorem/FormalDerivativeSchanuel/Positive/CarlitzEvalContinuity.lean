import FormalDerivativeSchanuel.Positive.CarlitzPeriodKernel

/-!
# Carlitz 指数在部分周期上的极限与周期识别（25 号 · 第 3 步·解析形式，q = 2）

* **零点处的序列连续性**：若 `w_N → 0`，则 `e_C(w_N) → 0`。证明：`v(w_N) → 0`
  （`v` 连续且 `v` 满射），故最终 `v(w_N) < exp(min K 1)`；逐项
  `v(D_n⁻¹w_N^{2^n}) ≤ exp(min K 1)`（`n ≥ 1` 时 `(m−n)2^n ≤ m`），
  于是 `v(e_C(w_N)) < exp K`；
* **部分周期**：`π_N := (u²·ω_N)⁻¹ → π̃ = (u²·Ω(θ))⁻¹`；
* **周期识别的解析等价形式**：`e_C(π̃) = 0 ↔ e_C(π_N) → 0`。
  后者是纯渐近陈述（数值上 `ord(e_C(π_N)) = 2^{N+1}−3`），把精确恒等式
  `e_C(π̃)=0` 归约为部分周期上的一致收敛估计，是后续逻辑块的目标。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace Omega

open Filter
open scoped Topology WithZeroTopology

/-! ## 零点处的序列连续性 -/

/-- **零点处的序列连续性**：若 `w_N → 0`，则 `e_C(w_N) → 0`。 -/
theorem tendsto_expCarlitzEval_zero_seq {w : ℕ → KInf} (hw : Tendsto w atTop (𝓝 0)) :
    Tendsto (fun n => expCarlitzEval (w n)) atTop (𝓝 0) := by
  apply tendsto_zero_of_valuation_tendsto
  rw [(WithZeroTopology.hasBasis_nhds_zero
    (Γ₀ := WithZero (Multiplicative ℤ))).tendsto_right_iff]
  intro g hg
  obtain ⟨K, hK⟩ : ∃ K : ℤ, g = (WithZero.exp K : WithZero (Multiplicative ℤ)) :=
    ⟨WithZero.log g, (WithZero.exp_log hg).symm⟩
  have hv : Tendsto (fun n => Valued.v (w n)) atTop (𝓝 0) := by
    have hcont : Continuous (Valued.v : KInf → WithZero (Multiplicative ℤ)) :=
      Valued.continuous_valuation_of_surjective v_surjective
    have h := (hcont.tendsto (0 : KInf)).comp hw
    rw [map_zero] at h
    exact h
  have hev : ∀ᶠ n in atTop,
      Valued.v (w n) < (WithZero.exp (min K 1) : WithZero (Multiplicative ℤ)) :=
    (WithZeroTopology.hasBasis_nhds_zero
      (Γ₀ := WithZero (Multiplicative ℤ))).tendsto_right_iff.mp hv _ (by simp)
  filter_upwards [hev] with n hn
  rw [hK]
  by_cases hn0 : w n = 0
  · rw [hn0, expCarlitzEval_zero, map_zero]
    exact (zero_lt_iff.mpr (by simp) :
      (0 : WithZero (Multiplicative ℤ)) < (WithZero.exp K : WithZero (Multiplicative ℤ)))
  · obtain ⟨m, hm⟩ : ∃ m : ℤ,
        Valued.v (w n) = (WithZero.exp m : WithZero (Multiplicative ℤ)) :=
      ⟨WithZero.log (Valued.v (w n)),
        (WithZero.exp_log (by
          intro h
          exact hn0 ((Valuation.zero_iff (Valued.v : Valuation KInf _)).mp h))).symm⟩
    have hm_lt : m < min K 1 := by
      rw [hm] at hn
      exact WithZero.exp_lt_exp.mp hn
    have hm1 : m ≤ 1 := le_of_lt (lt_of_lt_of_le hm_lt (min_le_right K 1))
    have hmK : m < K := lt_of_lt_of_le hm_lt (min_le_left K 1)
    refine v_tsum_lt_of_lt (summable_expCarlitzEval (w n)) (by simp) ?_
    intro j
    rcases j with _ | j
    · rw [pow_zero, Carlitz.carlitzD_zero, inv_one, one_mul, pow_one, hm]
      exact WithZero.exp_lt_exp.mpr hmK
    · rw [v_expCarlitzEval_term hn0 hm (j + 1), WithZero.exp_lt_exp]
      have hpow : (((2 : ℕ) ^ (j + 1) : ℕ) : ℤ) = (2 : ℤ) ^ (j + 1) := by
        push_cast
        ring
      rw [hpow]
      have hcast : (1 : ℤ) ≤ ((j + 1 : ℕ) : ℤ) := by
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le j)
      have h2N : (2 : ℤ) ≤ (2 : ℤ) ^ (j + 1) := by
        calc (2 : ℤ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hmN : m - ((j + 1 : ℕ) : ℤ) ≤ 0 := by linarith
      have step1 : (m - ((j + 1 : ℕ) : ℤ)) * (2 : ℤ) ^ (j + 1)
          ≤ (m - ((j + 1 : ℕ) : ℤ)) * 2 :=
        mul_le_mul_of_nonpos_left h2N hmN
      have step2 : (m - ((j + 1 : ℕ) : ℤ)) * 2 ≤ m := by
        nlinarith [hm1, hcast]
      linarith

/-! ## 部分周期 -/

/-- **部分周期**：`π_N := (u²·ω_N)⁻¹`，其中 `ω_N = ∏_{i=1}^N (1 − θ·u^{2^i})`。 -/
noncomputable def partialPeriod (N : ℕ) : KInf := (uInf ^ 2 * omegaPart N)⁻¹

/-- 部分周期收敛到 Carlitz 周期 `π̃ = (u²·Ω(θ))⁻¹`。 -/
theorem tendsto_partialPeriod : Tendsto partialPeriod atTop (𝓝 carlitzPeriod) := by
  have h1 : Tendsto (fun N : ℕ => uInf ^ 2 * omegaPart N) atTop
      (𝓝 (uInf ^ 2 * omegaAtTheta)) :=
    tendsto_const_nhds.mul tendsto_omegaPart
  have h2 : uInf ^ 2 * omegaAtTheta = omegaValue := rfl
  rw [h2] at h1
  exact h1.inv₀ omegaValue_ne_zero

/-- `π_N + π̃ → 0`（特征 2）。 -/
theorem tendsto_partialPeriod_add :
    Tendsto (fun N : ℕ => partialPeriod N + carlitzPeriod) atTop (𝓝 0) := by
  have hconst : Tendsto (fun _ : ℕ => carlitzPeriod) atTop (𝓝 carlitzPeriod) :=
    tendsto_const_nhds
  have h := tendsto_partialPeriod.add hconst
  rw [CharTwo.add_self_eq_zero] at h
  exact h

/-- `π̃ + π_N → 0`（特征 2）。 -/
theorem tendsto_carlitzPeriod_add :
    Tendsto (fun N : ℕ => carlitzPeriod + partialPeriod N) atTop (𝓝 0) := by
  have hconst : Tendsto (fun _ : ℕ => carlitzPeriod) atTop (𝓝 carlitzPeriod) :=
    tendsto_const_nhds
  have h := hconst.add tendsto_partialPeriod
  rw [CharTwo.add_self_eq_zero] at h
  exact h

/-! ## 周期识别的解析等价形式 -/

/-- **部分周期求值趋零**：`e_C(π_N) → 0`。

这是周期识别的纯渐近形式；数值上 `ord(e_C(π_N)) = 2^{N+1}−3 → ∞`。 -/
def PartialPeriodKernelLimit : Prop :=
  Tendsto (fun N : ℕ => expCarlitzEval (partialPeriod N)) atTop (𝓝 0)

/-- **部分周期求值趋零 ⇒ 周期识别**。

`π̃ = π_N + (π_N + π̃)`，故 `e_C(π̃) = e_C(π_N) + e_C(π_N+π̃)`；
右端两项都趋于零（假设 + 序列连续性）。 -/
theorem periodIdentification_of_partialPeriodKernelLimit
    (h : PartialPeriodKernelLimit) : PeriodIdentification := by
  have h2 : Tendsto (fun N : ℕ => expCarlitzEval (partialPeriod N + carlitzPeriod))
      atTop (𝓝 0) :=
    tendsto_expCarlitzEval_zero_seq tendsto_partialPeriod_add
  have hsum : Tendsto (fun N : ℕ => expCarlitzEval (partialPeriod N)
      + expCarlitzEval (partialPeriod N + carlitzPeriod)) atTop (𝓝 (0 + 0)) :=
    h.add h2
  rw [add_zero] at hsum
  have heq : ∀ N, expCarlitzEval carlitzPeriod
      = expCarlitzEval (partialPeriod N)
        + expCarlitzEval (partialPeriod N + carlitzPeriod) := by
    intro N
    rw [← expCarlitzEval_add]
    congr 1
    rw [show partialPeriod N + (partialPeriod N + carlitzPeriod) = carlitzPeriod from by
      rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]]
  have hlim : Tendsto (fun N : ℕ => expCarlitzEval carlitzPeriod) atTop (𝓝 0) := by
    rw [funext heq]
    exact hsum
  exact tendsto_nhds_unique tendsto_const_nhds hlim

/-- **周期识别 ⇒ 部分周期求值趋零**。

`π_N = π̃ + (π̃ + π_N)`，故 `e_C(π_N) = e_C(π̃) + e_C(π̃+π_N)`；
由 `e_C(π̃)=0` 与序列连续性即得。 -/
theorem partialPeriodKernelLimit_of_periodIdentification
    (h : PeriodIdentification) : PartialPeriodKernelLimit := by
  have h2 : Tendsto (fun N : ℕ => expCarlitzEval (carlitzPeriod + partialPeriod N))
      atTop (𝓝 0) :=
    tendsto_expCarlitzEval_zero_seq tendsto_carlitzPeriod_add
  have heq : ∀ N, expCarlitzEval (partialPeriod N)
      = expCarlitzEval carlitzPeriod
        + expCarlitzEval (carlitzPeriod + partialPeriod N) := by
    intro N
    rw [← expCarlitzEval_add]
    congr 1
    rw [show carlitzPeriod + (carlitzPeriod + partialPeriod N) = partialPeriod N from by
      rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]]
  unfold PartialPeriodKernelLimit
  rw [funext heq, show expCarlitzEval carlitzPeriod = 0 from h]
  simpa using h2

/-- **周期识别 ⇔ 部分周期求值趋零**：精确恒等式与渐近陈述等价。 -/
theorem periodIdentification_iff_partialPeriodKernelLimit :
    PeriodIdentification ↔ PartialPeriodKernelLimit :=
  ⟨partialPeriodKernelLimit_of_periodIdentification,
    periodIdentification_of_partialPeriodKernelLimit⟩

end Omega
end Positive
end FormalDerivativeSchanuel
