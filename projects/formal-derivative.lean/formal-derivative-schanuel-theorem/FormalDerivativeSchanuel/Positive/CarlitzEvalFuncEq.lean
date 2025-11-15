import FormalDerivativeSchanuel.Positive.CarlitzEval

/-!
# Carlitz 指数求值的函数方程（25 号 · 第 3 步·函数层，q = 2）

`e_C(θz) = θ·e_C(z) + e_C(z)²`，即 `tsum` 求值 `e_C` 是 Carlitz 模
`C_θ(X) = θX + X²` 的指数。由此 `ker e_C` 对加法与 `θ`-乘法封闭
（即 `ker e_C` 是 `F₂[θ]`-子模），这是周期识别 `e_C(π̃) = 0` 的结构前提。

证明结构：
1. 特征 2 的平方和公式 `(Σ' f)² = Σ' f²`：部分和用 `CharTwo.sum_sq`，
   平方和的可和性由 `f n → 0` 与平方的连续性得到，最后取极限唯一；
2. 逐项恒等式 `D_{n+1}⁻¹·θ^{2^{n+1}} = θ·D_{n+1}⁻¹ + (D_n⁻¹)²`
   （由 `D_{n+1} = (θ^{2^{n+1}} − θ)·D_n²` 与 `θ^{2^{n+1}} = (θ^{2^{n+1}} − θ) + θ`）；
3. 用 `Summable.tsum_eq_zero_add` 拆出零次项，再用 `Summable.tsum_add` 合并、
   `tsum_mul_left` 提出 `θ`。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace Omega

open Filter
open scoped Topology WithZeroTopology

/-! ## 特征 2 的平方和 -/

/-- **平方保持可和性**：`f` 可和则 `f²` 可和（由 `f n → 0` 与平方的连续性）。 -/
theorem summable_pow_two (f : ℕ → KInf) (hf : Summable f) :
    Summable (fun n : ℕ => (f n) ^ 2) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero] at hf ⊢
  have h0 : (0 : KInf) ^ 2 = 0 := zero_pow (by norm_num : 2 ≠ 0)
  simpa [h0] using hf.pow 2

/-- **平方的 `tsum` 公式**（特征 2）：`(Σ' n, f n)² = Σ' n, (f n)²`。

部分和 `Σ_{n<N} f n` 的平方等于 `Σ_{n<N} f n²`（`CharTwo.sum_sq`）；
两边分别收敛到 `(Σ' f)²`（平方连续）与 `Σ' f²`（平方可和），极限唯一。 -/
theorem tsum_sq_charTwo (f : ℕ → KInf) (hf : Summable f) :
    (∑' n, f n) ^ 2 = ∑' n, (f n) ^ 2 := by
  have hf2 : Summable (fun n : ℕ => (f n) ^ 2) := summable_pow_two f hf
  have h1 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (f n) ^ 2) atTop
      (𝓝 (∑' n, (f n) ^ 2)) := hf2.hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, f n) ^ 2) atTop
      (𝓝 ((∑' n, f n) ^ 2)) := hf.hasSum.tendsto_sum_nat.pow 2
  have h3 : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, f n) ^ 2 = ∑ n ∈ Finset.range N, (f n) ^ 2 :=
    fun N => CharTwo.sum_sq (Finset.range N) f
  have h2' : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (f n) ^ 2) atTop
      (𝓝 ((∑' n, f n) ^ 2)) := by
    simpa only [h3] using h2
  exact tendsto_nhds_unique h2' h1

/-! ## 逐项恒等式 -/

/-- **逐项恒等式**：`D_{n+1}⁻¹·θ^{2^{n+1}} = θ·D_{n+1}⁻¹ + (D_n⁻¹)²`。

两边乘以 `D_{n+1} = (θ^{2^{n+1}} − θ)·D_n²`，化为特征 2 下的
`θ^{2^{n+1}} = θ + (θ^{2^{n+1}} − θ)`。 -/
theorem inv_carlitzD_succ_mul_theta_pow (n : ℕ) :
    (Carlitz.carlitzD thetaInf (n + 1))⁻¹ * thetaInf ^ (2 ^ (n + 1))
      = thetaInf * (Carlitz.carlitzD thetaInf (n + 1))⁻¹
        + ((Carlitz.carlitzD thetaInf n)⁻¹) ^ 2 := by
  have hD : Carlitz.carlitzD thetaInf (n + 1) ≠ 0 := carlitzD_thetaInf_ne_zero (n + 1)
  have hE : Carlitz.carlitzD thetaInf n ≠ 0 := carlitzD_thetaInf_ne_zero n
  refine mul_left_cancel₀ hD ?_
  rw [mul_add]
  have hL : Carlitz.carlitzD thetaInf (n + 1)
        * ((Carlitz.carlitzD thetaInf (n + 1))⁻¹ * thetaInf ^ (2 ^ (n + 1)))
      = thetaInf ^ (2 ^ (n + 1)) := by
    rw [← mul_assoc, mul_inv_cancel₀ hD, one_mul]
  have hR1 : Carlitz.carlitzD thetaInf (n + 1)
        * (thetaInf * (Carlitz.carlitzD thetaInf (n + 1))⁻¹) = thetaInf := by
    rw [mul_comm thetaInf ((Carlitz.carlitzD thetaInf (n + 1))⁻¹),
      ← mul_assoc, mul_inv_cancel₀ hD, one_mul]
  have hR2 : Carlitz.carlitzD thetaInf (n + 1)
        * ((Carlitz.carlitzD thetaInf n)⁻¹) ^ 2
      = thetaInf ^ (2 ^ (n + 1)) - thetaInf := by
    rw [Carlitz.carlitzD_succ]
    calc (thetaInf ^ 2 ^ (n + 1) - thetaInf) * Carlitz.carlitzD thetaInf n ^ 2
          * ((Carlitz.carlitzD thetaInf n)⁻¹) ^ 2
        = (thetaInf ^ 2 ^ (n + 1) - thetaInf)
            * (Carlitz.carlitzD thetaInf n ^ 2 * ((Carlitz.carlitzD thetaInf n)⁻¹) ^ 2) := by
            ring
      _ = (thetaInf ^ 2 ^ (n + 1) - thetaInf) * 1 := by
            rw [← mul_pow, mul_inv_cancel₀ hE, one_pow]
      _ = thetaInf ^ 2 ^ (n + 1) - thetaInf := mul_one _
  rw [hL, hR1, hR2]
  ring

/-! ## 函数方程 -/

/-- **Carlitz 指数函数方程**（`k∞` 上的求值语义）：`e_C(θz) = θ·e_C(z) + e_C(z)²`。 -/
theorem expCarlitzEval_thetaInf_mul (z : KInf) :
    expCarlitzEval (thetaInf * z)
      = thetaInf * expCarlitzEval z + expCarlitzEval z ^ 2 := by
  -- 零次项拆分
  have hsplit1 : expCarlitzEval (thetaInf * z)
      = thetaInf * z
        + ∑' n : ℕ, (Carlitz.carlitzD thetaInf (n + 1))⁻¹
            * (thetaInf * z) ^ (2 ^ (n + 1)) := by
    unfold expCarlitzEval
    rw [(summable_expCarlitzEval (thetaInf * z)).tsum_eq_zero_add]
    simp [Carlitz.carlitzD_zero]
  have hsplit2 : expCarlitzEval z
      = z + ∑' n : ℕ, (Carlitz.carlitzD thetaInf (n + 1))⁻¹ * z ^ (2 ^ (n + 1)) := by
    unfold expCarlitzEval
    rw [(summable_expCarlitzEval z).tsum_eq_zero_add]
    simp [Carlitz.carlitzD_zero]
  have hsplit3 : expCarlitzEval z ^ 2
      = ∑' n : ℕ, ((Carlitz.carlitzD thetaInf n)⁻¹ * z ^ (2 ^ n)) ^ 2 := by
    unfold expCarlitzEval
    exact tsum_sq_charTwo _ (summable_expCarlitzEval z)
  -- 可和性
  have htail : Summable (fun n : ℕ =>
      (Carlitz.carlitzD thetaInf (n + 1))⁻¹ * z ^ (2 ^ (n + 1))) :=
    (summable_nat_add_iff 1).mpr (summable_expCarlitzEval z)
  have hG : Summable (fun n : ℕ =>
      thetaInf * ((Carlitz.carlitzD thetaInf (n + 1))⁻¹ * z ^ (2 ^ (n + 1)))) :=
    htail.mul_left thetaInf
  have hH : Summable (fun n : ℕ => ((Carlitz.carlitzD thetaInf n)⁻¹ * z ^ (2 ^ n)) ^ 2) :=
    summable_pow_two _ (summable_expCarlitzEval z)
  -- 逐项恒等式（乘上 `z^{2^{n+1}}`）
  have hterm : ∀ n : ℕ,
      (Carlitz.carlitzD thetaInf (n + 1))⁻¹ * (thetaInf * z) ^ (2 ^ (n + 1))
        = thetaInf * ((Carlitz.carlitzD thetaInf (n + 1))⁻¹ * z ^ (2 ^ (n + 1)))
          + ((Carlitz.carlitzD thetaInf n)⁻¹ * z ^ (2 ^ n)) ^ 2 := by
    intro n
    rw [mul_pow, ← mul_assoc, inv_carlitzD_succ_mul_theta_pow n, add_mul, mul_pow, ← pow_mul]
    congr 1
    ring
  -- 主计算
  calc expCarlitzEval (thetaInf * z)
      = thetaInf * z + ∑' n : ℕ,
          (Carlitz.carlitzD thetaInf (n + 1))⁻¹ * (thetaInf * z) ^ (2 ^ (n + 1)) := hsplit1
    _ = thetaInf * z + ∑' n : ℕ,
          (thetaInf * ((Carlitz.carlitzD thetaInf (n + 1))⁻¹ * z ^ (2 ^ (n + 1)))
            + ((Carlitz.carlitzD thetaInf n)⁻¹ * z ^ (2 ^ n)) ^ 2) := by
        rw [tsum_congr hterm]
    _ = thetaInf * z
          + (thetaInf * (∑' n : ℕ, (Carlitz.carlitzD thetaInf (n + 1))⁻¹ * z ^ (2 ^ (n + 1)))
            + ∑' n : ℕ, ((Carlitz.carlitzD thetaInf n)⁻¹ * z ^ (2 ^ n)) ^ 2) := by
        rw [hG.tsum_add hH, tsum_mul_left]
    _ = thetaInf * (z + ∑' n : ℕ, (Carlitz.carlitzD thetaInf (n + 1))⁻¹ * z ^ (2 ^ (n + 1)))
          + ∑' n : ℕ, ((Carlitz.carlitzD thetaInf n)⁻¹ * z ^ (2 ^ n)) ^ 2 := by
        ring
    _ = thetaInf * expCarlitzEval z + expCarlitzEval z ^ 2 := by
        rw [← hsplit2, ← hsplit3]

/-! ## 核的 `F₂[θ]`-子模结构 -/

/-- **核对加法封闭**：`e_C(z) = e_C(w) = 0 → e_C(z+w) = 0`。 -/
theorem expCarlitzEval_add_eq_zero {z w : KInf}
    (hz : expCarlitzEval z = 0) (hw : expCarlitzEval w = 0) :
    expCarlitzEval (z + w) = 0 := by
  rw [expCarlitzEval_add, hz, hw, add_zero]

/-- **核对 `θ`-乘法封闭**：`e_C(z) = 0 → e_C(θz) = 0`。 -/
theorem expCarlitzEval_thetaInf_mul_eq_zero {z : KInf} (hz : expCarlitzEval z = 0) :
    expCarlitzEval (thetaInf * z) = 0 := by
  rw [expCarlitzEval_thetaInf_mul, hz, mul_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero]

/-- **核对 `θ`-幂乘法封闭**：`e_C(z) = 0 → e_C(θ^n·z) = 0`。 -/
theorem expCarlitzEval_thetaInf_pow_mul_eq_zero (n : ℕ) {z : KInf}
    (hz : expCarlitzEval z = 0) : expCarlitzEval (thetaInf ^ n * z) = 0 := by
  induction n generalizing z with
  | zero => simpa using hz
  | succ n ih =>
      rw [pow_succ, mul_assoc]
      exact ih (expCarlitzEval_thetaInf_mul_eq_zero hz)

end Omega
end Positive
end FormalDerivativeSchanuel
