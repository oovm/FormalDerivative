import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.RingTheory.PowerSeries.Basic

import FormalDerivativeSchanuel.Positive.OmegaLimit
import FormalDerivativeSchanuel.Positive.OmegaPoly

/-!
# `Ω(t)` 作为幂级数（25 号 · 第 2 步·函数层，q = 2）

有限层多项式 `Ω_N(t) = ∏_{i=1}^{N} (1 − t·u^{2^i})` 的每个系数随 `N` 收敛：
由递推

`coeff (k+1) Ω_{N+1} = coeff (k+1) Ω_N − coeff k Ω_N · u^{2^{N+1}}`，

差异的赋值被 `v(u^{2^{N+1}}) = exp(−2^{N+1})` 控制（乘以一个赋值 `≤ 1` 的系数），
故趋于零。于是每个系数都是 `k∞` 中的 Cauchy 序列，极限记为 `omegaCoeff k`，

`Ω(t) := Σ_k omegaCoeff k · t^k ∈ k∞[[t]]`。

这是 blueprint 第 2 步把点值 `Ω(θ)` 提升为函数 `Ω(t)` 的组合层；
零点与超越性留给后续块。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace Omega

open Filter
open scoped Topology WithZeroTopology

/-- `v(u^m) ≤ 1`（单项式的赋值不超过单位）。 -/
theorem v_uInf_pow_le_one (m : ℕ) : Valued.v (uInf ^ m : KInf) ≤ 1 := by
  rw [v_uInf_pow']
  have h : (-(m : ℤ)) ≤ 0 := by omega
  calc WithZero.exp (-(m : ℤ)) ≤ WithZero.exp 0 := WithZero.exp_le_exp.mpr h
    _ = 1 := WithZero.exp_zero

/-! ## 系数递推与赋值界 -/

/-- **系数递推**：`Ω_{N+1}(t) = Ω_N(t)·(1 − t·u^{2^{N+1}})`，故
`coeff (k+1) Ω_{N+1} = coeff (k+1) Ω_N − coeff k Ω_N · u^{2^{N+1}}`。 -/
theorem coeff_omegaPoly_succ_succ (N k : ℕ) :
    (omegaPoly (N + 1)).coeff (k + 1)
      = (omegaPoly N).coeff (k + 1)
        - (omegaPoly N).coeff k * uInf ^ (2 ^ (N + 1)) := by
  have h : omegaPoly N * (1 - Polynomial.C (uInf ^ (2 ^ (N + 1))) * Polynomial.X
      : Polynomial KInf)
      = omegaPoly N - (omegaPoly N * Polynomial.C (uInf ^ (2 ^ (N + 1)))) * Polynomial.X := by
    ring
  rw [omegaPoly, Finset.prod_range_succ, ← omegaPoly, h, Polynomial.coeff_sub,
    Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]

/-- `Ω_N` 的常数项为 `1`。 -/
theorem coeff_zero_omegaPoly (N : ℕ) : (omegaPoly N).coeff 0 = 1 := by
  induction N with
  | zero => simp [omegaPoly]
  | succ N ih =>
      have h : (omegaPoly (N + 1)).coeff 0 = (omegaPoly N).coeff 0 := by
        have h' : omegaPoly N * (1 - Polynomial.C (uInf ^ (2 ^ (N + 1))) * Polynomial.X
            : Polynomial KInf)
            = omegaPoly N
              - (omegaPoly N * Polynomial.C (uInf ^ (2 ^ (N + 1)))) * Polynomial.X := by
          ring
        rw [omegaPoly, Finset.prod_range_succ, ← omegaPoly, h', Polynomial.coeff_sub,
          Polynomial.coeff_mul_X_zero, sub_zero]
      rw [h, ih]

/-- **系数赋值界**：`Ω_N` 的每个系数赋值都不超过 `1`。 -/
theorem v_coeff_omegaPoly_le_one (N j : ℕ) :
    Valued.v ((omegaPoly N).coeff j) ≤ 1 := by
  induction N generalizing j with
  | zero =>
      rcases j with _ | j
      · simp [omegaPoly]
      · rw [omegaPoly, Finset.range_zero, Finset.prod_empty, Polynomial.coeff_one,
          if_neg (Nat.succ_ne_zero j), map_zero]
        exact zero_le
  | succ N ih =>
      rcases j with _ | k
      · have h : (omegaPoly (N + 1)).coeff 0 = (omegaPoly N).coeff 0 := by
          have h' : omegaPoly N * (1 - Polynomial.C (uInf ^ (2 ^ (N + 1))) * Polynomial.X
              : Polynomial KInf)
              = omegaPoly N
                - (omegaPoly N * Polynomial.C (uInf ^ (2 ^ (N + 1)))) * Polynomial.X := by
            ring
          rw [omegaPoly, Finset.prod_range_succ, ← omegaPoly, h', Polynomial.coeff_sub,
            Polynomial.coeff_mul_X_zero, sub_zero]
        rw [h]
        exact ih 0
      · rw [coeff_omegaPoly_succ_succ N k, sub_eq_add_neg]
        refine le_trans (Valuation.map_add Valued.v _ _) (max_le (ih (k + 1)) ?_)
        rw [Valuation.map_neg, Valuation.map_mul]
        calc Valued.v ((omegaPoly N).coeff k) * Valued.v (uInf ^ (2 ^ (N + 1)))
            ≤ 1 * Valued.v (uInf ^ (2 ^ (N + 1))) :=
              mul_le_mul_left (ih k) _
          _ = Valued.v (uInf ^ (2 ^ (N + 1))) := one_mul _
          _ ≤ 1 := v_uInf_pow_le_one (2 ^ (N + 1))

/-- **次数界**：`Ω_N` 是 `N` 个线性因子之积，故 `coeff j Ω_N = 0`（`j > N`）。 -/
theorem coeff_omegaPoly_eq_zero_of_lt (N j : ℕ) (hj : N < j) :
    (omegaPoly N).coeff j = 0 := by
  induction N generalizing j with
  | zero =>
      rw [omegaPoly, Finset.range_zero, Finset.prod_empty, Polynomial.coeff_one,
        if_neg (Nat.ne_of_gt hj)]
  | succ N ih =>
      rcases j with _ | k
      · omega
      · rw [coeff_omegaPoly_succ_succ N k]
        have h1 : (omegaPoly N).coeff (k + 1) = 0 := ih (k + 1) (by omega)
        have h2 : (omegaPoly N).coeff k = 0 := ih k (by omega)
        rw [h1, h2, zero_mul, sub_zero]

/-- **系数赋值上界**：`v(coeff j Ω_N) ≤ exp(2 − 2^{j+1})`。
最低次项是 `u^{2+4+…+2^j} = u^{2^{j+1}−2}`，其余项次数更高。 -/
theorem v_coeff_omegaPoly_bound (N j : ℕ) :
    Valued.v ((omegaPoly N).coeff j)
      ≤ WithZero.exp ((2 : ℤ) - (2 : ℤ) ^ (j + 1)) := by
  induction N generalizing j with
  | zero =>
      rcases j with _ | j
      · rw [omegaPoly, Finset.range_zero, Finset.prod_empty, Polynomial.coeff_one,
          if_pos rfl, map_one]
        have h : ((2 : ℤ) - (2 : ℤ) ^ (0 + 1)) = 0 := by norm_num
        rw [h, WithZero.exp_zero]
      · rw [omegaPoly, Finset.range_zero, Finset.prod_empty, Polynomial.coeff_one,
          if_neg (Nat.succ_ne_zero j), map_zero]
        exact zero_le
  | succ N ih =>
      rcases j with _ | k
      · rw [coeff_zero_omegaPoly, map_one]
        have h : ((2 : ℤ) - (2 : ℤ) ^ (0 + 1)) = 0 := by norm_num
        rw [h, WithZero.exp_zero]
      · by_cases hdeg : N + 1 < k + 1
        · rw [coeff_omegaPoly_eq_zero_of_lt (N + 1) (k + 1) hdeg, map_zero]
          exact zero_le
        · rw [coeff_omegaPoly_succ_succ N k, sub_eq_add_neg]
          refine le_trans (Valuation.map_add Valued.v _ _) (max_le (ih (k + 1)) ?_)
          rw [Valuation.map_neg, Valuation.map_mul, v_uInf_pow']
          calc Valued.v ((omegaPoly N).coeff k) * WithZero.exp (-(2 ^ (N + 1) : ℤ))
              ≤ WithZero.exp ((2 : ℤ) - (2 : ℤ) ^ (k + 1))
                  * WithZero.exp (-(2 ^ (N + 1) : ℤ)) := mul_le_mul_left (ih k) _
            _ = WithZero.exp (((2 : ℤ) - (2 : ℤ) ^ (k + 1)) + -(2 ^ (N + 1) : ℤ)) :=
                withZero_exp_mul _ _
            _ ≤ WithZero.exp ((2 : ℤ) - (2 : ℤ) ^ (k + 1 + 1)) := by
                rw [WithZero.exp_le_exp]
                have hk : k ≤ N := by omega
                have hp : (2 : ℤ) ^ (k + 1) ≤ (2 : ℤ) ^ (N + 1) :=
                  pow_le_pow_right₀ (by norm_num) (by omega)
                have hs : (2 : ℤ) ^ (k + 1 + 1) = (2 : ℤ) ^ (k + 1) * 2 := by
                  rw [pow_succ]
                rw [hs]
                omega

/-! ## 系数序列的极限 -/

/-- `exp(−2^{N+1}) → 0`。 -/
theorem tendsto_exp_neg_two_pow :
    Tendsto (fun N : ℕ => WithZero.exp (-(2 ^ (N + 1) : ℤ))) atTop (𝓝 0) := by
  rw [(WithZeroTopology.hasBasis_nhds_zero
    (Γ₀ := WithZero (Multiplicative ℤ))).tendsto_right_iff]
  intro g hg
  obtain ⟨k, hk⟩ : ∃ k : ℤ, g = WithZero.exp k :=
    ⟨WithZero.log g, (WithZero.exp_log hg).symm⟩
  refine Filter.eventually_atTop.mpr ⟨(-k).toNat, fun N hN => ?_⟩
  rw [hk, Set.mem_Iio, WithZero.exp_lt_exp]
  have hN' : ((-k).toNat : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
  by_cases hk0 : k < 0
  · have hkneg : (0 : ℤ) < -k := by omega
    have htoNat : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg (le_of_lt hkneg)
    have hlt : (N : ℤ) < (2 : ℤ) ^ (N + 1) := by
      have h := Nat.lt_two_pow_self (n := N + 1)
      have h' : ((N + 1 : ℕ) : ℤ) < ((2 ^ (N + 1) : ℕ) : ℤ) := by exact_mod_cast h
      push_cast at h' ⊢
      omega
    omega
  · have hknonneg : (0 : ℤ) ≤ k := by omega
    have hpos : (0 : ℤ) < (2 : ℤ) ^ (N + 1) := by positivity
    omega

/-- 系数差异的赋值趋于零：被 `exp(−2^{N+1})` 控制。 -/
theorem tendsto_valuation_coeff_omegaPoly_succ_sub (k : ℕ) :
    Tendsto (fun N => Valued.v ((omegaPoly (N + 1)).coeff (k + 1)
      - (omegaPoly N).coeff (k + 1))) atTop (𝓝 0) := by
  have hb := (WithZeroTopology.hasBasis_nhds_zero
    (Γ₀ := WithZero (Multiplicative ℤ))).tendsto_right_iff.mp tendsto_exp_neg_two_pow
  rw [(WithZeroTopology.hasBasis_nhds_zero
    (Γ₀ := WithZero (Multiplicative ℤ))).tendsto_right_iff]
  intro g hg
  filter_upwards [hb g hg] with N hN
  have hNlt : WithZero.exp (-(2 ^ (N + 1) : ℤ)) < g := hN
  refine lt_of_le_of_lt ?_ hNlt
  have hdiff : (omegaPoly (N + 1)).coeff (k + 1)
      - (omegaPoly N).coeff (k + 1)
      = -((omegaPoly N).coeff k * uInf ^ (2 ^ (N + 1))) := by
    rw [coeff_omegaPoly_succ_succ N k]
    ring
  rw [hdiff, Valuation.map_neg, Valuation.map_mul, v_uInf_pow']
  calc Valued.v ((omegaPoly N).coeff k)
        * WithZero.exp (-(2 ^ (N + 1) : ℤ))
      ≤ 1 * WithZero.exp (-(2 ^ (N + 1) : ℤ)) :=
        mul_le_mul_left (v_coeff_omegaPoly_le_one N k) _
    _ = WithZero.exp (-(2 ^ (N + 1) : ℤ)) := one_mul _

/-- **系数差异趋于零**（`k = 0` 时为恒零序列）。 -/
theorem tendsto_coeff_omegaPoly_succ_sub (k : ℕ) :
    Tendsto (fun N => (omegaPoly (N + 1)).coeff k
      - (omegaPoly N).coeff k) atTop (𝓝 0) := by
  rcases k with _ | k
  · have hzero : (fun N => (omegaPoly (N + 1)).coeff 0
        - (omegaPoly N).coeff 0) = fun _ => 0 := by
      funext N
      rw [coeff_zero_omegaPoly, coeff_zero_omegaPoly, sub_self]
    rw [hzero]
    exact tendsto_const_nhds
  · exact tendsto_zero_of_valuation_tendsto (tendsto_valuation_coeff_omegaPoly_succ_sub k)

/-- 每个系数序列都是 Cauchy 序列。 -/
theorem cauchySeq_coeff_omegaPoly (k : ℕ) :
    CauchySeq (fun N => (omegaPoly N).coeff k) :=
  cauchySeq_of_tendsto_sub (tendsto_coeff_omegaPoly_succ_sub k)

/-- `Ω(t)` 的第 `k` 个系数：`lim_N coeff k Ω_N`。 -/
noncomputable def omegaCoeff (k : ℕ) : KInf :=
  Classical.choose (cauchySeq_tendsto_of_complete (cauchySeq_coeff_omegaPoly k))

/-- 系数序列趋于 `omegaCoeff k`。 -/
theorem tendsto_omegaCoeff (k : ℕ) :
    Tendsto (fun N => (omegaPoly N).coeff k) atTop (𝓝 (omegaCoeff k)) :=
  Classical.choose_spec (cauchySeq_tendsto_of_complete (cauchySeq_coeff_omegaPoly k))

/-- **赋值极限引理**：若 `f N → a` 且所有 `v(f N) ≤ B`，则 `v a ≤ B`。 -/
theorem v_le_of_tendsto {a : KInf} {f : ℕ → KInf} {B : WithZero (Multiplicative ℤ)}
    (h : Tendsto f atTop (𝓝 a)) (hB : ∀ N, Valued.v (f N) ≤ B) : Valued.v a ≤ B := by
  by_cases ha : Valued.v a = 0
  · rw [ha]
    exact zero_le
  · have hconst : {y : KInf | Valued.v y = Valued.v a} ∈ 𝓝 a :=
      Valued.locally_const ha
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h.eventually hconst)
    calc Valued.v a = Valued.v (f N) := (hN N le_rfl).symm
      _ ≤ B := hB N

/-- **`omegaCoeff` 的赋值上界**：`v(a_j) ≤ exp(2 − 2^{j+1})`。 -/
theorem v_omegaCoeff_le (j : ℕ) :
    Valued.v (omegaCoeff j) ≤ WithZero.exp ((2 : ℤ) - (2 : ℤ) ^ (j + 1)) :=
  v_le_of_tendsto (tendsto_omegaCoeff j) fun N => v_coeff_omegaPoly_bound N j

/-! ## 系数与有限层系数之差 -/

/-- **单步差异的赋值界**：`v(coeff j Ω_{N+1} − coeff j Ω_N) ≤ exp(−2^{N+1})`。 -/
theorem v_coeff_succ_sub_le (N j : ℕ) :
    Valued.v ((omegaPoly (N + 1)).coeff j - (omegaPoly N).coeff j)
      ≤ WithZero.exp (-(2 ^ (N + 1) : ℤ)) := by
  rcases j with _ | k
  · have h : (omegaPoly (N + 1)).coeff 0 - (omegaPoly N).coeff 0 = 0 := by
      rw [coeff_zero_omegaPoly, coeff_zero_omegaPoly, sub_self]
    rw [h, map_zero]
    exact zero_le
  · have h : (omegaPoly (N + 1)).coeff (k + 1) - (omegaPoly N).coeff (k + 1)
        = -((omegaPoly N).coeff k * uInf ^ (2 ^ (N + 1))) := by
      rw [coeff_omegaPoly_succ_succ N k]
      ring
    rw [h, Valuation.map_neg, Valuation.map_mul, v_uInf_pow']
    calc Valued.v ((omegaPoly N).coeff k) * WithZero.exp (-(2 ^ (N + 1) : ℤ))
        ≤ 1 * WithZero.exp (-(2 ^ (N + 1) : ℤ)) :=
          mul_le_mul_left (v_coeff_omegaPoly_le_one N k) _
      _ = WithZero.exp (-(2 ^ (N + 1) : ℤ)) := one_mul _

/-- **望远镜估计**：`v(coeff j Ω_M − coeff j Ω_N) ≤ exp(−2^{N+1})`（`N ≤ M`）。 -/
theorem v_coeff_sub_le {N M : ℕ} (hNM : N ≤ M) (j : ℕ) :
    Valued.v ((omegaPoly M).coeff j - (omegaPoly N).coeff j)
      ≤ WithZero.exp (-(2 ^ (N + 1) : ℤ)) := by
  induction M with
  | zero =>
      have hN0 : N = 0 := Nat.eq_zero_of_le_zero hNM
      subst hN0
      rw [sub_self, map_zero]
      exact zero_le
  | succ M ih =>
      rcases Nat.eq_or_lt_of_le hNM with hEq | hLt
      · subst hEq
        rw [sub_self, map_zero]
        exact zero_le
      · have hNM' : N ≤ M := by omega
        have hsplit : (omegaPoly (M + 1)).coeff j - (omegaPoly N).coeff j
            = ((omegaPoly M).coeff j - (omegaPoly N).coeff j)
              + ((omegaPoly (M + 1)).coeff j - (omegaPoly M).coeff j) := by
          ring
        rw [hsplit]
        refine le_trans (Valuation.map_add Valued.v _ _) (max_le (ih hNM') ?_)
        calc Valued.v ((omegaPoly (M + 1)).coeff j - (omegaPoly M).coeff j)
            ≤ WithZero.exp (-(2 ^ (M + 1) : ℤ)) := v_coeff_succ_sub_le M j
          _ ≤ WithZero.exp (-(2 ^ (N + 1) : ℤ)) := by
              rw [WithZero.exp_le_exp]
              have hp : (2 : ℤ) ^ (N + 1) ≤ (2 : ℤ) ^ (M + 1) :=
                pow_le_pow_right₀ (by norm_num) (by omega)
              omega

/-- **极限层的差异界**：`v(a_j − coeff j Ω_N) ≤ exp(−2^{N+1})`（`j ≤ N`）。 -/
theorem v_omegaCoeff_sub_coeff_le {N j : ℕ} (hj : j ≤ N) :
    Valued.v (omegaCoeff j - (omegaPoly N).coeff j)
      ≤ WithZero.exp (-(2 ^ (N + 1) : ℤ)) := by
  have hlim : Tendsto (fun m : ℕ => (omegaPoly (m + N)).coeff j - (omegaPoly N).coeff j)
      atTop (𝓝 (omegaCoeff j - (omegaPoly N).coeff j)) := by
    have h1 : Tendsto (fun m : ℕ => (omegaPoly (m + N)).coeff j) atTop (𝓝 (omegaCoeff j)) :=
      (tendsto_omegaCoeff j).comp (tendsto_add_atTop_nat N)
    simpa using h1.sub tendsto_const_nhds
  exact v_le_of_tendsto hlim fun m => v_coeff_sub_le (by omega : N ≤ m + N) j

/-- **函数层 `Ω(t) ∈ k∞[[t]]`**：系数为 `omegaCoeff`。 -/
noncomputable def omegaSeries : PowerSeries KInf := PowerSeries.mk omegaCoeff

/-- `Ω(t)` 的系数就是 `omegaCoeff`。 -/
theorem coeff_omegaSeries (k : ℕ) :
    PowerSeries.coeff k omegaSeries = omegaCoeff k :=
  PowerSeries.coeff_mk k omegaCoeff

/-- 常数项：`omegaCoeff 0 = 1`。 -/
theorem omegaCoeff_zero : omegaCoeff 0 = 1 := by
  have h : (fun N => (omegaPoly N).coeff 0) = fun _ => (1 : KInf) := by
    funext N
    exact coeff_zero_omegaPoly N
  have ht := tendsto_omegaCoeff 0
  rw [h] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

/-- `Ω(t)` 的常数项为 `1`。 -/
theorem coeff_zero_omegaSeries : PowerSeries.coeff 0 omegaSeries = 1 := by
  rw [coeff_omegaSeries, omegaCoeff_zero]

/-- **`Ω(t) ≠ 0`**（常数项非零）。 -/
theorem omegaSeries_ne_zero : omegaSeries ≠ 0 := by
  intro h
  have h0 := coeff_zero_omegaSeries
  rw [h] at h0
  simp at h0

end Omega
end Positive
end FormalDerivativeSchanuel
