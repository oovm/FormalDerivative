import FormalDerivativeSchanuel.Positive.OmegaHalfEmbed
import FormalDerivativeSchanuel.Positive.OmegaPoly

/-!
# `Ω` 在 `θ^{2^i}` 处取零（25 号 · 第 2 步·零点层，q = 2）

有限层恒等式 `Ω_N(θ^{2^i}) = 0`（`1 ≤ i ≤ N`）在 `H` 中给出部分和

`Σ_{j≤N} coeff_j(Ω_N) · c^j = 0`，`c = embedHalf (θ^{2^i})`。

把 `Ω` 的真实系数 `a_j` 与有限层系数比较：由系数差界

`v(a_j − coeff_j Ω_N) ≤ exp(−2^{N+1})`（`j ≤ N`），

得到 `v(Σ_{j≤N} a_j c^j) ≤ exp(N·2^i − 2^{N+1}) → 0`。于是

`lim_{N→∞} Σ_{j≤N} a_j c^j = 0`，

即 **`Ω` 在 `c = θ^{2^i}` 处取零**（序列形式）。这是 blueprint 第 2 步
“无穷多个不同零点”的起点。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace Omega

open Filter Polynomial
open scoped Topology WithZeroTopology

/-! ## 赋值界的搬运 -/

/-- **赋值界的搬运**：`k∞` 中 `v x ≤ exp B` 蕴含 `H` 中 `v(embedHalf x) ≤ exp B`。 -/
theorem v_embedHalf_le_of_v_le {x : KInf} {B : ℤ}
    (h : Valued.v x ≤ WithZero.exp B) :
    Valued.v (embedHalf x) ≤ WithZero.exp (B : ℚ) := by
  by_cases hx : x = 0
  · rw [hx, map_zero, map_zero]
    exact zero_le
  · have hK : -(x.order) ≤ B := by
      have h1 : Valued.v x = WithZero.exp (-(x.order)) := v_eq_exp_neg_order hx
      rw [h1] at h
      exact WithZero.exp_le_exp.mp h
    rw [v_embedHalf_of_ne hx]
    apply WithZero.exp_le_exp.mpr
    have hcast : intToRatHom x.order = ((x.order : ℤ) : ℚ) := by simp [intToRatHom]
    rw [hcast]
    exact_mod_cast hK

/-- **系数差的 `H` 版本**：`v(embedHalf(a_j − coeff_j Ω_N)) ≤ exp(−2^{N+1})`。 -/
theorem v_embedHalf_sub_coeff_le {N j : ℕ} (hj : j ≤ N) :
    Valued.v (embedHalf (omegaCoeff j - (omegaPoly N).coeff j))
      ≤ WithZero.exp (-(2 ^ (N + 1) : ℚ)) := by
  have h := v_omegaCoeff_sub_coeff_le hj
  have h' := v_embedHalf_le_of_v_le (B := -(2 ^ (N + 1) : ℤ)) h
  simpa using h'

/-! ## 求值点与部分和 -/

/-- 零点 `c_i = embedHalf (θ^{2^i}) ∈ H`。 -/
noncomputable def omegaZero (i : ℕ) : KHalf := embedHalf (thetaInf ^ (2 ^ i))

/-- `Ω` 在 `z` 处的第 `N` 个部分和 `Σ_{j≤N} a_j z^j`。 -/
noncomputable def omegaEvalSum (z : KHalf) (N : ℕ) : KHalf :=
  ∑ j ∈ Finset.range (N + 1), embedHalf (omegaCoeff j) * z ^ j

/-- `Ω_N` 的次数不超过 `N`。 -/
theorem natDegree_omegaPoly_le (N : ℕ) : (omegaPoly N).natDegree ≤ N :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm =>
    coeff_omegaPoly_eq_zero_of_lt N m hm

/-! ## 有限层的求值恒等式 -/

/-- `embedHalf` 与多项式求值交换：`embedHalf (Ω_N(c)) = Σ_j embedHalf(coeff_j Ω_N)·c'^j`。 -/
theorem embedHalf_eval_omegaPoly (N i : ℕ) :
    embedHalf ((omegaPoly N).eval (thetaInf ^ (2 ^ i)))
      = ∑ j ∈ Finset.range (N + 1),
          embedHalf ((omegaPoly N).coeff j) * (embedHalf (thetaInf ^ (2 ^ i))) ^ j := by
  have hdeg : (omegaPoly N).natDegree < N + 1 := by
    have := natDegree_omegaPoly_le N
    omega
  rw [Polynomial.eval_eq_sum_range' hdeg, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul, map_pow]

/-- **部分和之差**：`Σ_j a_j c^j = Σ_j (a_j − coeff_j Ω_N) c^j`（`1 ≤ i ≤ N`）。 -/
theorem omegaEvalSum_eq_sum_sub {i N : ℕ} (hi1 : 1 ≤ i) (hiN : i ≤ N) :
    omegaEvalSum (omegaZero i) N
      = ∑ j ∈ Finset.range (N + 1),
          embedHalf (omegaCoeff j - (omegaPoly N).coeff j) * (omegaZero i) ^ j := by
  have hzero : embedHalf ((omegaPoly N).eval (thetaInf ^ (2 ^ i))) = 0 := by
    rw [omegaPoly_eval_pow_eq_zero N i hi1 hiN, map_zero]
  have h0 : ∑ j ∈ Finset.range (N + 1),
      embedHalf ((omegaPoly N).coeff j) * (omegaZero i) ^ j = 0 := by
    rw [omegaZero, ← embedHalf_eval_omegaPoly N i]
    exact hzero
  rw [omegaEvalSum]
  calc ∑ j ∈ Finset.range (N + 1), embedHalf (omegaCoeff j) * (omegaZero i) ^ j
      = ∑ j ∈ Finset.range (N + 1), embedHalf (omegaCoeff j) * (omegaZero i) ^ j - 0 :=
        (sub_zero _).symm
    _ = ∑ j ∈ Finset.range (N + 1), embedHalf (omegaCoeff j) * (omegaZero i) ^ j
          - ∑ j ∈ Finset.range (N + 1),
              embedHalf ((omegaPoly N).coeff j) * (omegaZero i) ^ j := by rw [h0]
    _ = ∑ j ∈ Finset.range (N + 1),
          (embedHalf (omegaCoeff j) * (omegaZero i) ^ j
            - embedHalf ((omegaPoly N).coeff j) * (omegaZero i) ^ j) :=
        (Finset.sum_sub_distrib _ _).symm
    _ = ∑ j ∈ Finset.range (N + 1),
          embedHalf (omegaCoeff j - (omegaPoly N).coeff j) * (omegaZero i) ^ j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [map_sub, sub_mul]

/-! ## 部分和的赋值界 -/

/-- 有限和的赋值被逐项赋值界控制。 -/
theorem v_sum_le_of_forall {ι : Type*} {s : Finset ι} {g : ι → KHalf}
    {B : WithZero (Multiplicative ℚ)} (h : ∀ j ∈ s, Valued.v (g j) ≤ B) :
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

/-- `(exp a) * (exp b) = exp (a + b)`（`ℚ` 值群）。 -/
theorem withZero_exp_mul_rat (a b : ℚ) :
    WithZero.exp a * WithZero.exp b = WithZero.exp (a + b) := by
  rw [WithZero.exp_eq_coe_ofAdd, WithZero.exp_eq_coe_ofAdd, WithZero.exp_eq_coe_ofAdd,
    ← WithZero.coe_mul, ofAdd_add]

/-- **部分和的赋值界**：`v(Σ_{j≤N} a_j c^j) ≤ exp(N·2^i − 2^{N+1})`。 -/
theorem v_omegaEvalSum_le {i N : ℕ} (hi1 : 1 ≤ i) (hiN : i ≤ N) :
    Valued.v (omegaEvalSum (omegaZero i) N)
      ≤ WithZero.exp (((N : ℚ) * (2 : ℚ) ^ i) - (2 : ℚ) ^ (N + 1)) := by
  rw [omegaEvalSum_eq_sum_sub hi1 hiN]
  refine v_sum_le_of_forall fun j hj => ?_
  rw [Finset.mem_range] at hj
  have hjN : j ≤ N := by omega
  have hvz : Valued.v ((omegaZero i) ^ j) = WithZero.exp ((j : ℚ) * (2 : ℚ) ^ i) := by
    rw [map_pow, omegaZero, v_embedHalf_thetaInf_pow, ← WithZero.exp_nsmul]
    congr 1
    rw [nsmul_eq_mul]
    push_cast
    ring
  rw [Valuation.map_mul, hvz]
  calc Valued.v (embedHalf (omegaCoeff j - (omegaPoly N).coeff j))
        * WithZero.exp ((j : ℚ) * (2 : ℚ) ^ i)
      ≤ WithZero.exp (-(2 ^ (N + 1) : ℚ)) * WithZero.exp ((j : ℚ) * (2 : ℚ) ^ i) :=
        mul_le_mul_left (v_embedHalf_sub_coeff_le hjN) _
    _ = WithZero.exp (-(2 ^ (N + 1) : ℚ) + (j : ℚ) * (2 : ℚ) ^ i) :=
        withZero_exp_mul_rat _ _
    _ ≤ WithZero.exp (((N : ℚ) * (2 : ℚ) ^ i) - (2 : ℚ) ^ (N + 1)) := by
        rw [WithZero.exp_le_exp]
        have hjle : (j : ℚ) * (2 : ℚ) ^ i ≤ (N : ℚ) * (2 : ℚ) ^ i := by
          have h2 : (0 : ℚ) ≤ (2 : ℚ) ^ i := by positivity
          have hjQ : (j : ℚ) ≤ (N : ℚ) := by exact_mod_cast hjN
          nlinarith
        linarith

/-! ## 指数界的极限 -/

/-- `2n ≤ 2^n`（`n ≥ 2`）。 -/
theorem two_mul_le_two_pow {n : ℕ} (hn : 2 ≤ n) : 2 * n ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
      rcases Nat.lt_or_ge n 2 with hlt | hge
      · interval_cases n
        · norm_num
        · norm_num
      · have ih' : 2 * n ≤ 2 ^ n := ih hge
        have h2n : 2 ≤ 2 ^ n := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
        calc 2 * (n + 1) = 2 * n + 2 := by ring
          _ ≤ 2 ^ n + 2 ^ n := by omega
          _ = 2 ^ (n + 1) := by rw [pow_succ]; ring

/-- 最终（指数增长战胜线性增长）：`N·2^i ≤ 2^N` 对充分大的 `N` 成立。 -/
theorem eventually_nat_mul_two_pow_le_two_pow (i : ℕ) :
    ∀ᶠ N : ℕ in atTop, (N : ℚ) * (2 : ℚ) ^ i ≤ (2 : ℚ) ^ N := by
  refine Filter.eventually_atTop.mpr ⟨2 * i + 2, fun N hN => ?_⟩
  have hNat : N * 2 ^ i ≤ 2 ^ N := by
    obtain ⟨k, rfl⟩ : ∃ k, N = k + i := ⟨N - i, by omega⟩
    have hk2 : 2 ≤ k := by omega
    have h1 : 2 * k ≤ 2 ^ k := two_mul_le_two_pow hk2
    have h2 : k + i ≤ 2 ^ k := by omega
    calc (k + i) * 2 ^ i ≤ 2 ^ k * 2 ^ i := Nat.mul_le_mul_right _ h2
      _ = 2 ^ (k + i) := by rw [← pow_add]
  exact_mod_cast hNat

/-- `exp(−2^N) → 0`（`ℚ` 值群）。 -/
theorem tendsto_exp_neg_two_pow_rat :
    Tendsto (fun N : ℕ => WithZero.exp (-(2 ^ N : ℚ))) atTop (𝓝 0) := by
  rw [(WithZeroTopology.hasBasis_nhds_zero
    (Γ₀ := WithZero (Multiplicative ℚ))).tendsto_right_iff]
  intro g hg
  obtain ⟨q, hq⟩ : ∃ q : ℚ, g = WithZero.exp q :=
    ⟨WithZero.log g, (WithZero.exp_log hg).symm⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (-q)
  refine Filter.eventually_atTop.mpr ⟨m + 1, fun N hN => ?_⟩
  rw [hq, Set.mem_Iio, WithZero.exp_lt_exp]
  have hm2 : -q < (2 : ℚ) ^ m := by
    have h1 : (m : ℚ) < (2 : ℚ) ^ m := by
      exact_mod_cast Nat.lt_two_pow_self (n := m)
    linarith
  have hp : (2 : ℚ) ^ m ≤ (2 : ℚ) ^ N :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

/-- **指数界的极限**：`exp(N·2^i − 2^{N+1}) → 0`。 -/
theorem tendsto_exp_eval_bound (i : ℕ) :
    Tendsto (fun N : ℕ => WithZero.exp (((N : ℚ) * (2 : ℚ) ^ i) - (2 : ℚ) ^ (N + 1)))
      atTop (𝓝 0) := by
  rw [(WithZeroTopology.hasBasis_nhds_zero
    (Γ₀ := WithZero (Multiplicative ℚ))).tendsto_right_iff]
  intro g hg
  have hbase := (WithZeroTopology.hasBasis_nhds_zero
    (Γ₀ := WithZero (Multiplicative ℚ))).tendsto_right_iff.mp
    tendsto_exp_neg_two_pow_rat g hg
  filter_upwards [hbase, eventually_nat_mul_two_pow_le_two_pow i] with N hN hle
  have hle' : ((N : ℚ) * (2 : ℚ) ^ i) - (2 : ℚ) ^ (N + 1) ≤ -(2 : ℚ) ^ N := by
    have hpow : (2 : ℚ) ^ (N + 1) = (2 : ℚ) ^ N * 2 := by rw [pow_succ]
    linarith
  exact lt_of_le_of_lt (WithZero.exp_le_exp.mpr hle') (by simpa using hN)

/-! ## 零点 -/

/-- **`Ω` 在 `c_i = θ^{2^i}` 处取零**（序列形式）：`Σ_{j≤N} a_j c_i^j → 0`。 -/
theorem tendsto_omegaEvalSum_zero {i : ℕ} (hi1 : 1 ≤ i) :
    Tendsto (fun N => omegaEvalSum (omegaZero i) N) atTop (𝓝 0) := by
  apply tendsto_zero_of_valuation_tendsto'
  rw [(WithZeroTopology.hasBasis_nhds_zero
    (Γ₀ := WithZero (Multiplicative ℚ))).tendsto_right_iff]
  intro g hg
  have hlim := (WithZeroTopology.hasBasis_nhds_zero
    (Γ₀ := WithZero (Multiplicative ℚ))).tendsto_right_iff.mp
    (tendsto_exp_eval_bound i) g hg
  filter_upwards [hlim, Filter.eventually_atTop.mpr ⟨i, fun N hN => hN⟩] with N hN hNi
  exact lt_of_le_of_lt (v_omegaEvalSum_le hi1 hNi) (by simpa using hN)

end Omega
end Positive
end FormalDerivativeSchanuel
