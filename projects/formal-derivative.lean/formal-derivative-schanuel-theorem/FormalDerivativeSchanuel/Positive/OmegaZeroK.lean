import FormalDerivativeSchanuel.Positive.OmegaZero

/-!
# `Ω` 在 `θ^{2^i}` 处取零（`k∞` 版本，25 号 · 第 2 步）

上一块在 `H` 中证明了部分和 `Σ_{j≤N} a_j c^j → 0`。本块把同一结论直接落在
完备域 `k∞ = F₂((u))` 中：
`c = θ^{2^i}`，`v(c^j) = exp(j·2^i)`，系数差界 `v(a_j − coeff_j Ω_N) ≤ exp(−2^{N+1})`
给出
`v(Σ_{j≤N} a_j c^j) ≤ exp(N·2^i − 2^{N+1}) → 0`。

`k∞` 版本是后续整函数/求值论证的底座（`k∞` 完备，`H` 的完备性未在库中给出）。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace Omega

open Filter Polynomial
open scoped Topology WithZeroTopology

/-- `k∞` 中的部分和 `Σ_{j≤N} a_j z^j`。 -/
noncomputable def omegaEvalSumK (z : KInf) (N : ℕ) : KInf :=
  ∑ j ∈ Finset.range (N + 1), omegaCoeff j * z ^ j

/-- `v(θ^{2^i}) = exp(2^i)`。 -/
theorem v_thetaInf_pow (i : ℕ) :
    Valued.v (thetaInf ^ (2 ^ i) : KInf) = WithZero.exp ((2 ^ i : ℕ) : ℤ) := by
  rw [map_pow, v_thetaInf, ← WithZero.exp_nsmul]
  congr 1
  rw [nsmul_eq_mul, mul_one]

/-- `v((θ^{2^i})^j) = exp(j·2^i)`。 -/
theorem v_thetaInf_pow_pow (i j : ℕ) :
    Valued.v ((thetaInf ^ (2 ^ i) : KInf) ^ j)
      = WithZero.exp ((j : ℤ) * ((2 ^ i : ℕ) : ℤ)) := by
  rw [map_pow, v_thetaInf_pow, ← WithZero.exp_nsmul]
  congr 1

/-- 有限和的赋值被逐项界控制（`ℤ` 值群）。 -/
theorem v_sum_le_of_forall_int {ι : Type*} {s : Finset ι} {g : ι → KInf}
    {B : WithZero (Multiplicative ℤ)} (h : ∀ j ∈ s, Valued.v (g j) ≤ B) :
    Valued.v (∑ j ∈ s, g j) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty, map_zero]
      exact zero_le
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      refine le_trans (Valuation.map_add Valued.v _ _) (max_le (h a (Finset.mem_insert_self a s)) ?_)
      exact ih fun j hj => h j (Finset.mem_insert_of_mem hj)

/-- **部分和的赋值界（`k∞` 版本）**：`v(Σ_{j≤N} a_j c^j) ≤ exp(N·2^i − 2^{N+1})`。 -/
theorem v_omegaEvalSumK_le {i N : ℕ} (hi1 : 1 ≤ i) (hiN : i ≤ N) :
    Valued.v (omegaEvalSumK (thetaInf ^ (2 ^ i)) N)
      ≤ WithZero.exp (((N : ℤ) * ((2 ^ i : ℕ) : ℤ)) - ((2 : ℤ) ^ (N + 1))) := by
  have hdeg : (omegaPoly N).natDegree < N + 1 := by
    have h := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      (fun m hm => coeff_omegaPoly_eq_zero_of_lt N m hm)
    omega
  have heval : (omegaPoly N).eval (thetaInf ^ (2 ^ i))
      = ∑ j ∈ Finset.range (N + 1), (omegaPoly N).coeff j * (thetaInf ^ (2 ^ i)) ^ j :=
    Polynomial.eval_eq_sum_range' hdeg _
  have h0 : ∑ j ∈ Finset.range (N + 1),
      (omegaPoly N).coeff j * (thetaInf ^ (2 ^ i)) ^ j = 0 := by
    rw [← heval, omegaPoly_eval_pow_eq_zero N i hi1 hiN]
  have hdiff : ∑ j ∈ Finset.range (N + 1),
        omegaCoeff j * (thetaInf ^ (2 ^ i)) ^ j
      = ∑ j ∈ Finset.range (N + 1),
          (omegaCoeff j - (omegaPoly N).coeff j) * (thetaInf ^ (2 ^ i)) ^ j := by
    calc ∑ j ∈ Finset.range (N + 1), omegaCoeff j * (thetaInf ^ (2 ^ i)) ^ j
        = ∑ j ∈ Finset.range (N + 1), omegaCoeff j * (thetaInf ^ (2 ^ i)) ^ j - 0 :=
          (sub_zero _).symm
      _ = ∑ j ∈ Finset.range (N + 1), omegaCoeff j * (thetaInf ^ (2 ^ i)) ^ j
            - ∑ j ∈ Finset.range (N + 1),
                (omegaPoly N).coeff j * (thetaInf ^ (2 ^ i)) ^ j := by rw [h0]
      _ = ∑ j ∈ Finset.range (N + 1),
            (omegaCoeff j * (thetaInf ^ (2 ^ i)) ^ j
              - (omegaPoly N).coeff j * (thetaInf ^ (2 ^ i)) ^ j) :=
          (Finset.sum_sub_distrib _ _).symm
      _ = ∑ j ∈ Finset.range (N + 1),
            (omegaCoeff j - (omegaPoly N).coeff j) * (thetaInf ^ (2 ^ i)) ^ j := by
          apply Finset.sum_congr rfl
          intro j _
          ring
  rw [omegaEvalSumK, hdiff]
  refine v_sum_le_of_forall_int fun j hj => ?_
  rw [Finset.mem_range] at hj
  have hjN : j ≤ N := by omega
  rw [Valuation.map_mul, v_thetaInf_pow_pow i j]
  calc Valued.v (omegaCoeff j - (omegaPoly N).coeff j)
        * WithZero.exp ((j : ℤ) * ((2 ^ i : ℕ) : ℤ))
      ≤ WithZero.exp (-(2 ^ (N + 1) : ℤ)) * WithZero.exp ((j : ℤ) * ((2 ^ i : ℕ) : ℤ)) :=
        mul_le_mul_left (v_omegaCoeff_sub_coeff_le hjN) _
    _ = WithZero.exp (-(2 ^ (N + 1) : ℤ) + (j : ℤ) * ((2 ^ i : ℕ) : ℤ)) :=
        withZero_exp_mul _ _
    _ ≤ WithZero.exp (((N : ℤ) * ((2 ^ i : ℕ) : ℤ)) - ((2 : ℤ) ^ (N + 1))) := by
        rw [WithZero.exp_le_exp]
        have h2 : (0 : ℤ) ≤ ((2 ^ i : ℕ) : ℤ) := by positivity
        have hjle : (j : ℤ) * ((2 ^ i : ℕ) : ℤ) ≤ (N : ℤ) * ((2 ^ i : ℕ) : ℤ) := by
          have hjQ : (j : ℤ) ≤ (N : ℤ) := by exact_mod_cast hjN
          nlinarith
        linarith

/-- `N·2^i ≤ 2^N`（`N ≥ 2i+2`，`ℤ` 版本）。 -/
theorem int_mul_two_pow_le_two_pow {i N : ℕ} (hN : 2 * i + 2 ≤ N) :
    (N : ℤ) * ((2 ^ i : ℕ) : ℤ) ≤ (2 : ℤ) ^ N := by
  have hNat : N * 2 ^ i ≤ 2 ^ N := by
    obtain ⟨k, rfl⟩ : ∃ k, N = k + i := ⟨N - i, by omega⟩
    have hk2 : 2 ≤ k := by omega
    have h1 : 2 * k ≤ 2 ^ k := two_mul_le_two_pow hk2
    have h2 : k + i ≤ 2 ^ k := by omega
    calc (k + i) * 2 ^ i ≤ 2 ^ k * 2 ^ i := Nat.mul_le_mul_right _ h2
      _ = 2 ^ (k + i) := by rw [← pow_add]
  exact_mod_cast hNat

/-- `N·2^i ≤ 2^N` 对充分大的 `N`（`ℤ` 版本）。 -/
theorem eventually_int_mul_two_pow_le_two_pow (i : ℕ) :
    ∀ᶠ N : ℕ in atTop, (N : ℤ) * ((2 ^ i : ℕ) : ℤ) ≤ (2 : ℤ) ^ N :=
  Filter.eventually_atTop.mpr ⟨2 * i + 2, fun _ hN => int_mul_two_pow_le_two_pow hN⟩

/-- **指数界的极限（`ℤ` 版本）**：`exp(N·2^i − 2^{N+1}) → 0`。 -/
theorem tendsto_exp_eval_bound_int (i : ℕ) :
    Tendsto (fun N : ℕ =>
      WithZero.exp (((N : ℤ) * ((2 ^ i : ℕ) : ℤ)) - ((2 : ℤ) ^ (N + 1))))
      atTop (𝓝 0) := by
  rw [(WithZeroTopology.hasBasis_nhds_zero
    (Γ₀ := WithZero (Multiplicative ℤ))).tendsto_right_iff]
  intro g hg
  obtain ⟨k, hk⟩ : ∃ k : ℤ, g = WithZero.exp k :=
    ⟨WithZero.log g, (WithZero.exp_log hg).symm⟩
  set m : ℕ := (-k).toNat + 1 with hmdef
  have hmk : -k < (m : ℤ) := by
    have h2 : ((m : ℕ) : ℤ) = ((-k).toNat : ℤ) + 1 := by simp [hmdef]
    rw [h2]
    by_cases h : 0 ≤ -k
    · rw [Int.toNat_of_nonneg h]
      omega
    · have h' : -k ≤ 0 := by omega
      rw [Int.toNat_of_nonpos h']
      omega
  refine Filter.eventually_atTop.mpr ⟨max m (2 * i + 2), fun N hN => ?_⟩
  rw [hk, Set.mem_Iio, WithZero.exp_lt_exp]
  have hNm : m ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : 2 * i + 2 ≤ N := le_trans (le_max_right _ _) hN
  have hpow : (2 : ℤ) ^ m ≤ (2 : ℤ) ^ N :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hm_lt : (m : ℤ) < (2 : ℤ) ^ N := by
    have h1 : (m : ℤ) < (2 : ℤ) ^ m := by
      have h1' : (m : ℤ) < ((2 ^ m : ℕ) : ℤ) := by
        exact_mod_cast Nat.lt_two_pow_self (n := m)
      simpa using h1'
    linarith
  have hle : (N : ℤ) * ((2 ^ i : ℕ) : ℤ) ≤ (2 : ℤ) ^ N :=
    int_mul_two_pow_le_two_pow hN2
  have hpow2 : (2 : ℤ) ^ (N + 1) = (2 : ℤ) ^ N * 2 := by rw [pow_succ]
  linarith

/-- **`Ω` 在 `θ^{2^i}` 处取零**（`k∞` 中序列形式）：`Σ_{j≤N} a_j c^j → 0`。 -/
theorem tendsto_omegaEvalSumK_zero {i : ℕ} (hi1 : 1 ≤ i) :
    Tendsto (fun N => omegaEvalSumK (thetaInf ^ (2 ^ i)) N) atTop (𝓝 0) := by
  apply tendsto_zero_of_valuation_tendsto
  rw [(WithZeroTopology.hasBasis_nhds_zero
    (Γ₀ := WithZero (Multiplicative ℤ))).tendsto_right_iff]
  intro g hg
  have hlim := (WithZeroTopology.hasBasis_nhds_zero
    (Γ₀ := WithZero (Multiplicative ℤ))).tendsto_right_iff.mp
    (tendsto_exp_eval_bound_int i) g hg
  filter_upwards [hlim, Filter.eventually_atTop.mpr ⟨i, fun N hN => hN⟩] with N hN hNi
  exact lt_of_le_of_lt (v_omegaEvalSumK_le hi1 hNi) (by simpa using hN)

end Omega
end Positive
end FormalDerivativeSchanuel
