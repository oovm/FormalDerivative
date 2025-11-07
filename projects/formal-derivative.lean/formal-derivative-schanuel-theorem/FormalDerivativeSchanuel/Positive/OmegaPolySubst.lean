import FormalDerivativeSchanuel.Positive.OmegaEval

/-!
# `Ω` 的截断与幂次系数界（25 号 · 第 2 步·多项式替换层，q = 2）

定义截断 `S_N(t) = Σ_{j≤N} a_j t^j`（作为幂级数），并证明：

* `coeff_j S_N = a_j`（`j ≤ N`）、`= 0`（`j > N`）；
* `v(coeff_j S_N) ≤ exp(2 − 2^{j+1})`（与 `Ω` 相同）；
* 一般系数界下的幂次衰减：若 `v(coeff_j g) ≤ exp(C0 − 2^j)`，则
  `v(coeff_j (g^k)) ≤ exp(C0·k − 2^{⌊j/k⌋})`。

由第一条，`S_N` 满足与 `Ω` 相同的界，故 `(S_N)^k` 的系数也满足 `exp(2k − 2^{⌊j/k⌋})`。
这是多项式 `P(t, S_N)` 一致系数界的基础。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace Omega

open Filter Polynomial
open scoped Topology WithZeroTopology

/-- `Ω` 的截断 `S_N = Σ_{j≤N} a_j t^j`。 -/
noncomputable def omegaTrunc (N : ℕ) : PowerSeries KInf :=
  ∑ j ∈ Finset.range (N + 1), PowerSeries.C (omegaCoeff j) * PowerSeries.X ^ j

/-- 截断系数（`j ≤ N`）。 -/
theorem coeff_omegaTrunc {N j : ℕ} (hj : j ≤ N) :
    PowerSeries.coeff j (omegaTrunc N) = omegaCoeff j := by
  rw [omegaTrunc, map_sum, Finset.sum_eq_single j]
  · rw [PowerSeries.coeff_C_mul_X_pow, if_pos rfl]
  · intro b _ hbj
    rw [PowerSeries.coeff_C_mul_X_pow, if_neg (Ne.symm hbj)]
  · intro hjnot
    exact absurd (Finset.mem_range.mpr (by omega)) hjnot

/-- 截断系数（`j > N`）。 -/
theorem coeff_omegaTrunc_eq_zero {N j : ℕ} (hj : N < j) :
    PowerSeries.coeff j (omegaTrunc N) = 0 := by
  rw [omegaTrunc, map_sum]
  apply Finset.sum_eq_zero
  intro b hb
  rw [Finset.mem_range] at hb
  rw [PowerSeries.coeff_C_mul_X_pow, if_neg]
  omega

/-- 截断的系数界与 `Ω` 相同。 -/
theorem v_coeff_omegaTrunc (N j : ℕ) :
    Valued.v (PowerSeries.coeff j (omegaTrunc N))
      ≤ WithZero.exp ((2 : ℤ) - (2 : ℤ) ^ (j + 1)) := by
  by_cases h : j ≤ N
  · rw [coeff_omegaTrunc h]
    exact v_omegaCoeff_le j
  · rw [coeff_omegaTrunc_eq_zero (by omega), map_zero]
    exact zero_le

/-- **一般系数界下的幂次衰减**：`v(coeff_j g) ≤ exp(C0 − 2^j)` ⇒
`v(coeff_j (g^k)) ≤ exp(C0·k − 2^{⌊j/k⌋})`。 -/
theorem v_coeff_pow_le_of_coeff_bound {g : PowerSeries KInf} {C0 : ℤ}
    (hg : ∀ j, Valued.v (PowerSeries.coeff j g) ≤ WithZero.exp (C0 - (2 : ℤ) ^ j))
    (k : ℕ) (hk : 1 ≤ k) (j : ℕ) :
    Valued.v (PowerSeries.coeff j (g ^ k))
      ≤ WithZero.exp (C0 * k - (2 : ℤ) ^ (j / k)) := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · subst hk0
        have hcast : ((0 + 1 : ℕ) : ℤ) = 1 := by norm_num
        rw [pow_one, Nat.div_one, hcast, mul_one]
        exact hg j
      · rw [pow_succ, PowerSeries.coeff_mul]
        refine v_sum_le_of_forall_int fun x hx => ?_
        have hxsum : x.1 + x.2 = j := (Finset.HasAntidiagonal.mem_antidiagonal).mp hx
        rw [Valuation.map_mul]
        have h1 : Valued.v (PowerSeries.coeff x.1 (g ^ k))
            ≤ WithZero.exp (C0 * k - (2 : ℤ) ^ (x.1 / k)) := ih hkpos x.1
        have h2 : Valued.v (PowerSeries.coeff x.2 g)
            ≤ WithZero.exp (C0 - (2 : ℤ) ^ x.2) := hg x.2
        calc Valued.v (PowerSeries.coeff x.1 (g ^ k)) * Valued.v (PowerSeries.coeff x.2 g)
            ≤ WithZero.exp (C0 * k - (2 : ℤ) ^ (x.1 / k))
              * WithZero.exp (C0 - (2 : ℤ) ^ x.2) := mul_le_mul h1 h2 zero_le zero_le
          _ = WithZero.exp ((C0 * k - (2 : ℤ) ^ (x.1 / k)) + (C0 - (2 : ℤ) ^ x.2)) :=
              withZero_exp_mul _ _
          _ ≤ WithZero.exp (C0 * (k + 1) - (2 : ℤ) ^ (j / (k + 1))) := by
              rw [WithZero.exp_le_exp]
              have hx2 : x.2 = j - x.1 := by omega
              rw [hx2]
              have hx1 : x.1 ≤ j := by omega
              have hge := pow_div_add_pow_ge (j := j) (k := k) (a := x.1) hkpos hx1
              push_cast
              linarith

/-- **截断幂的系数衰减**：`v(coeff_j (S_N^k)) ≤ exp(2k − 2^{⌊j/k⌋})`。 -/
theorem v_coeff_omegaTrunc_pow (N k : ℕ) (hk : 1 ≤ k) (j : ℕ) :
    Valued.v (PowerSeries.coeff j (omegaTrunc N ^ k))
      ≤ WithZero.exp ((2 * k : ℤ) - (2 : ℤ) ^ (j / k)) := by
  refine v_coeff_pow_le_of_coeff_bound (C0 := 2) ?_ k hk j
  intro m
  refine le_trans (v_coeff_omegaTrunc N m) ?_
  rw [WithZero.exp_le_exp]
  push_cast
  have hp : (2 : ℤ) ^ m ≤ (2 : ℤ) ^ (m + 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

end Omega
end Positive
end FormalDerivativeSchanuel
