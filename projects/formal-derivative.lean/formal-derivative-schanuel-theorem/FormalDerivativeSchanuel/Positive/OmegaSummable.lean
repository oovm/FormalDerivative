import FormalDerivativeSchanuel.Positive.OmegaPow
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

/-!
# `Ω^k` 在零点处的可和性（25 号 · 第 2 步·可和层，q = 2）

`k∞` 是完备非阿基米德域（本块补上 `NonarchimedeanRing` 实例）。对 `c = θ^{2^i}`：

`v(coeff_j(Ω^k)·c^j) ≤ exp(2k − 2^{⌊j/k⌋} + j·2^i) → 0`，

因为指数 `2^{⌊j/k⌋}` 最终战胜任意固定线性项 `j·2^i + C`。于是由共有限可和判据

`Summable (fun j => coeff_j(Ω^k) · c^j)`。

这是 `tsum`-求值环同态（`eval_c(Ω^{k+1})=eval_c(Ω^k)·eval_c(Ω)`）的度量前提。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace Omega

open Filter
open scoped Topology WithZeroTopology

/-- `k∞` 是完备非阿基米德环。 -/
instance : NonarchimedeanRing KInf :=
  (Valued.v : Valuation KInf (WithZero (Multiplicative ℤ))).subgroups_basis.nonarchimedean

/-- 指数增长战胜任意固定线性项：`q·A ≤ 2^q` 最终成立。 -/
theorem eventually_mul_le_two_pow (A : ℕ) :
    ∀ᶠ q : ℕ in atTop, (q : ℤ) * (A : ℤ) ≤ (2 : ℤ) ^ q := by
  refine Filter.eventually_atTop.mpr ⟨2 * A + 2, fun q hq => ?_⟩
  have hAle : (A : ℤ) ≤ ((2 ^ A : ℕ) : ℤ) := by
    have := Nat.lt_two_pow_self (n := A)
    exact_mod_cast Nat.le_of_lt this
  have h1 : (q : ℤ) * (A : ℤ) ≤ (q : ℤ) * ((2 ^ A : ℕ) : ℤ) :=
    mul_le_mul_of_nonneg_left hAle (by positivity)
  have h2 : (q : ℤ) * ((2 ^ A : ℕ) : ℤ) ≤ (2 : ℤ) ^ q := int_mul_two_pow_le_two_pow hq
  linarith

/-- **指数增长最终战胜线性项**：`j·2^i + C ≤ 2^{⌊j/k⌋}` 最终成立（`k ≥ 1`）。 -/
theorem eventually_pow_div_dominates (k i : ℕ) (hk : 1 ≤ k) (C : ℤ) :
    ∀ᶠ j : ℕ in atTop, (j : ℤ) * ((2 ^ i : ℕ) : ℤ) + C ≤ (2 : ℤ) ^ (j / k) := by
  set A : ℕ := k * 2 ^ i + 1 + (k * 2 ^ i + C).toNat with hA
  obtain ⟨Q, hQ⟩ := Filter.eventually_atTop.mp (eventually_mul_le_two_pow A)
  refine Filter.eventually_atTop.mpr ⟨k * max Q 1, fun j hj => ?_⟩
  have hqQ : Q ≤ j / k := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < k)]
    calc Q * k ≤ max Q 1 * k := Nat.mul_le_mul_right _ (le_max_left _ _)
      _ = k * max Q 1 := by ring
      _ ≤ j := hj
  have hq1 : 1 ≤ j / k := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < k)]
    have h1 : k ≤ max Q 1 * k := by
      calc k = 1 * k := (one_mul k).symm
        _ ≤ max Q 1 * k := Nat.mul_le_mul_right _ (le_max_right _ _)
    calc 1 * k = k := one_mul k
      _ ≤ max Q 1 * k := h1
      _ = k * max Q 1 := by ring
      _ ≤ j := hj
  have hqA : ((j / k : ℕ) : ℤ) * (A : ℤ) ≤ (2 : ℤ) ^ (j / k) := hQ (j / k) hqQ
  have hB : (k * 2 ^ i + C : ℤ) ≤ ((k * 2 ^ i + C).toNat : ℤ) + 1 := by
    by_cases h : 0 ≤ (k * 2 ^ i + C : ℤ)
    · rw [Int.toNat_of_nonneg h]
      omega
    · rw [Int.toNat_of_nonpos (by omega : (k * 2 ^ i + C : ℤ) ≤ 0)]
      omega
  have hAdef : (A : ℤ) = (k : ℤ) * ((2 ^ i : ℕ) : ℤ)
      + (1 + (((k * 2 ^ i + C).toNat : ℕ) : ℤ)) := by
    simp [hA]
    push_cast
    ring
  have hq1' : (1 : ℤ) ≤ ((j / k : ℕ) : ℤ) := by exact_mod_cast hq1
  have hjle : (j : ℤ) ≤ ((j / k : ℕ) : ℤ) * (k : ℤ) + (k : ℤ) := by
    have hdm : k * (j / k) + j % k = j := Nat.div_add_mod j k
    have hmod : j % k < k := Nat.mod_lt j (by omega : 0 < k)
    have hle : j ≤ k * (j / k) + k := by omega
    have hle' : (j : ℤ) ≤ ((k * (j / k) + k : ℕ) : ℤ) := by exact_mod_cast hle
    push_cast at hle' ⊢
    linarith
  have h2i : (0 : ℤ) ≤ ((2 ^ i : ℕ) : ℤ) := by positivity
  have hmain : (j : ℤ) * ((2 ^ i : ℕ) : ℤ) + C ≤ ((j / k : ℕ) : ℤ) * (A : ℤ) := by
    have step1 : (j : ℤ) * ((2 ^ i : ℕ) : ℤ)
        ≤ (((j / k : ℕ) : ℤ) * (k : ℤ) + (k : ℤ)) * ((2 ^ i : ℕ) : ℤ) := by
      exact mul_le_mul_of_nonneg_right hjle h2i
    have hb : (k : ℤ) * ((2 ^ i : ℕ) : ℤ) + C
        ≤ ((j / k : ℕ) : ℤ) * (1 + (((k * 2 ^ i + C).toNat : ℕ) : ℤ)) := by
      have hb1 : (k : ℤ) * ((2 ^ i : ℕ) : ℤ) + C
          ≤ 1 + (((k * 2 ^ i + C).toNat : ℕ) : ℤ) := by
        have hcast : (k : ℤ) * ((2 ^ i : ℕ) : ℤ) = ((k * 2 ^ i : ℕ) : ℤ) := by push_cast; ring
        rw [hcast]
        linarith
      have hB0 : (0 : ℤ) ≤ 1 + (((k * 2 ^ i + C).toNat : ℕ) : ℤ) := by positivity
      nlinarith [hb1, hq1', hB0]
    have step2 : (((j / k : ℕ) : ℤ) * (k : ℤ) + (k : ℤ)) * ((2 ^ i : ℕ) : ℤ) + C
        ≤ ((j / k : ℕ) : ℤ) * (A : ℤ) := by
      rw [hAdef]
      nlinarith [hb]
    linarith
  linarith

/-- **指数界的极限**：`exp(2k + j·2^i − 2^{⌊j/k⌋}) → 0`（`k ≥ 1`）。 -/
theorem tendsto_exp_pow_div (k i : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun j : ℕ =>
      WithZero.exp ((2 * k : ℤ) + (j : ℤ) * ((2 ^ i : ℕ) : ℤ) - (2 : ℤ) ^ (j / k)))
      atTop (𝓝 0) := by
  rw [(WithZeroTopology.hasBasis_nhds_zero
    (Γ₀ := WithZero (Multiplicative ℤ))).tendsto_right_iff]
  intro g hg
  obtain ⟨K, hK⟩ : ∃ K : ℤ, g = WithZero.exp K :=
    ⟨WithZero.log g, (WithZero.exp_log hg).symm⟩
  have hev := eventually_pow_div_dominates k i hk (2 * k - K + 1)
  filter_upwards [hev] with j hj
  rw [hK, Set.mem_Iio, WithZero.exp_lt_exp]
  linarith

/-- **`Ω^k` 系数在零点处的赋值界**：
`v(coeff_j(Ω^k)·c^j) ≤ exp(2k + j·2^i − 2^{⌊j/k⌋})`。 -/
theorem v_coeff_omegaSeries_pow_mul_le (k i : ℕ) (hk : 1 ≤ k) (j : ℕ) :
    Valued.v (PowerSeries.coeff j (omegaSeries ^ k) * (thetaInf ^ (2 ^ i)) ^ j)
      ≤ WithZero.exp ((2 * k : ℤ) + (j : ℤ) * ((2 ^ i : ℕ) : ℤ) - (2 : ℤ) ^ (j / k)) := by
  rw [Valuation.map_mul, v_thetaInf_pow_pow]
  have h1 : Valued.v (PowerSeries.coeff j (omegaSeries ^ k))
      ≤ WithZero.exp ((2 * k : ℤ) - (2 : ℤ) ^ (j / k)) := v_coeff_omegaSeries_pow_le k hk j
  calc Valued.v (PowerSeries.coeff j (omegaSeries ^ k))
        * WithZero.exp ((j : ℤ) * ((2 ^ i : ℕ) : ℤ))
      ≤ WithZero.exp ((2 * k : ℤ) - (2 : ℤ) ^ (j / k))
        * WithZero.exp ((j : ℤ) * ((2 ^ i : ℕ) : ℤ)) :=
        mul_le_mul h1 le_rfl zero_le zero_le
    _ = WithZero.exp (((2 * k : ℤ) - (2 : ℤ) ^ (j / k))
          + (j : ℤ) * ((2 ^ i : ℕ) : ℤ)) := withZero_exp_mul _ _
    _ = WithZero.exp ((2 * k : ℤ) + (j : ℤ) * ((2 ^ i : ℕ) : ℤ) - (2 : ℤ) ^ (j / k)) := by
        congr 1
        ring

/-- **`Ω^k` 在零点处的系数序列可和**：`Summable (fun j => coeff_j(Ω^k)·c^j)`。 -/
theorem summable_coeff_pow_mul_zero (k i : ℕ) (hk : 1 ≤ k) :
    Summable (fun j : ℕ =>
      PowerSeries.coeff j (omegaSeries ^ k) * (thetaInf ^ (2 ^ i)) ^ j) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop]
  apply tendsto_zero_of_valuation_tendsto
  rw [(WithZeroTopology.hasBasis_nhds_zero
    (Γ₀ := WithZero (Multiplicative ℤ))).tendsto_right_iff]
  intro g hg
  have hlim := (WithZeroTopology.hasBasis_nhds_zero
    (Γ₀ := WithZero (Multiplicative ℤ))).tendsto_right_iff.mp
    (tendsto_exp_pow_div k i hk) g hg
  filter_upwards [hlim] with j hj
  exact lt_of_le_of_lt (v_coeff_omegaSeries_pow_mul_le k i hk j) hj

end Omega
end Positive
end FormalDerivativeSchanuel
