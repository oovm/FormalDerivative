import FormalDerivativeSchanuel.Positive.OmegaZeroK

/-!
# `Ω` 的幂的系数衰减（25 号 · 第 2 步·求值层，q = 2）

`Ω(t)^k` 的系数仍以指数速度衰减。记

`coeff_j (Ω^k) = Σ_{j_1+…+j_k=j} a_{j_1}⋯a_{j_k}`。

由单项界 `v(a_j) ≤ exp(2 − 2^{j+1})` 与卷积下标的算术引理

`2^{a/k} + 2^{j−a} ≥ 2^{j/(k+1)}`（`a ≤ j`），

归纳得到

`v(coeff_j (Ω^k)) ≤ exp(2k − 2^{⌊j/k⌋})`。

这保证 `Σ_j coeff_j(Ω^k)·c^j` 对每个 `c = θ^{2^i}` 收敛（指数 `2^{j/k}` 战胜线性项
`j·2^i`），是“多项式 `P(t,Ω)` 在零点求值”的度量输入。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace Omega

open Filter Polynomial
open scoped Topology WithZeroTopology

/-- 卷积下标的算术引理：`2^{a/k} + 2^{j−a} ≥ 2^{j/(k+1)}`（`a ≤ j`，`k ≥ 1`）。 -/
theorem pow_div_add_pow_ge {j k a : ℕ} (hk : 1 ≤ k) (ha : a ≤ j) :
    (2 : ℤ) ^ (j / (k + 1)) ≤ (2 : ℤ) ^ (a / k) + (2 : ℤ) ^ (j - a) := by
  by_cases h : j / (k + 1) ≤ a / k
  · have h1 : (2 : ℤ) ^ (j / (k + 1)) ≤ (2 : ℤ) ^ (a / k) :=
      pow_le_pow_right₀ (by norm_num) h
    have h2 : (0 : ℤ) ≤ (2 : ℤ) ^ (j - a) := by positivity
    linarith
  · push_neg at h
    have hq : a / k < j / (k + 1) := h
    have hlt : a < (j / (k + 1)) * k := by
      have := (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mp hq
      simpa [mul_comm] using this
    have hmul : (j / (k + 1)) * (k + 1) ≤ j := Nat.div_mul_le_self j (k + 1)
    have hja : j / (k + 1) ≤ j - a := by
      have h1 : ((j / (k + 1)) : ℤ) * (k + 1) ≤ (j : ℤ) := by exact_mod_cast hmul
      have h2 : (a : ℤ) < ((j / (k + 1)) : ℤ) * k := by exact_mod_cast hlt
      have h3 : ((j / (k + 1)) : ℤ) ≤ (j : ℤ) - a := by nlinarith
      have h4 : ((j - a : ℕ) : ℤ) = (j : ℤ) - a := by rw [Nat.cast_sub ha]
      rw [← h4] at h3
      exact_mod_cast h3
    have h1 : (2 : ℤ) ^ (j / (k + 1)) ≤ (2 : ℤ) ^ (j - a) :=
      pow_le_pow_right₀ (by norm_num) hja
    have h2 : (0 : ℤ) ≤ (2 : ℤ) ^ (a / k) := by positivity
    linarith

/-- **`Ω^k` 的系数衰减**：`v(coeff_j (Ω^k)) ≤ exp(2k − 2^{⌊j/k⌋})`（`k ≥ 1`）。 -/
theorem v_coeff_omegaSeries_pow_le (k : ℕ) (hk : 1 ≤ k) (j : ℕ) :
    Valued.v (PowerSeries.coeff j (omegaSeries ^ k))
      ≤ WithZero.exp ((2 * k : ℤ) - (2 : ℤ) ^ (j / k)) := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · subst hk0
        rw [pow_one, coeff_omegaSeries, Nat.div_one, Nat.add_zero]
        refine le_trans (v_omegaCoeff_le j) ?_
        rw [WithZero.exp_le_exp]
        push_cast
        have hp : (2 : ℤ) ^ j ≤ (2 : ℤ) ^ (j + 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      · rw [pow_succ, PowerSeries.coeff_mul]
        refine v_sum_le_of_forall_int fun x hx => ?_
        have hxsum : x.1 + x.2 = j := (Finset.HasAntidiagonal.mem_antidiagonal).mp hx
        rw [Valuation.map_mul]
        have h1 : Valued.v (PowerSeries.coeff x.1 (omegaSeries ^ k))
            ≤ WithZero.exp ((2 * k : ℤ) - (2 : ℤ) ^ (x.1 / k)) := ih hkpos x.1
        have h2 : Valued.v (PowerSeries.coeff x.2 omegaSeries)
            ≤ WithZero.exp ((2 : ℤ) - (2 : ℤ) ^ x.2) := by
          rw [coeff_omegaSeries]
          refine le_trans (v_omegaCoeff_le x.2) ?_
          rw [WithZero.exp_le_exp]
          have hp : (2 : ℤ) ^ x.2 ≤ (2 : ℤ) ^ (x.2 + 1) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          linarith
        calc Valued.v (PowerSeries.coeff x.1 (omegaSeries ^ k))
              * Valued.v (PowerSeries.coeff x.2 omegaSeries)
            ≤ WithZero.exp ((2 * k : ℤ) - (2 : ℤ) ^ (x.1 / k))
              * WithZero.exp ((2 : ℤ) - (2 : ℤ) ^ x.2) :=
              mul_le_mul h1 h2 zero_le zero_le
          _ = WithZero.exp (((2 * k : ℤ) - (2 : ℤ) ^ (x.1 / k))
                + ((2 : ℤ) - (2 : ℤ) ^ x.2)) := withZero_exp_mul _ _
          _ ≤ WithZero.exp ((2 * (k + 1) : ℤ) - (2 : ℤ) ^ (j / (k + 1))) := by
              rw [WithZero.exp_le_exp]
              have hx2 : x.2 = j - x.1 := by omega
              rw [hx2]
              have hx1 : x.1 ≤ j := by omega
              have hge := pow_div_add_pow_ge (j := j) (k := k) (a := x.1) hkpos hx1
              push_cast
              linarith

end Omega
end Positive
end FormalDerivativeSchanuel
