import FormalDerivativeParity.Estimates.RemainderWeights
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Derivative

/-!
# 奇偶生成函数：`G_N(1)`、`G_N(-1)` 与形式导数读数

固定偶数 `N`，在素数窗口 `W_N` 上定义截断生成多项式

    G_N(T) = Σ_{p ∈ W_N} w(p) · 1_{Ω(N-p) ≤ 2} · T^{Ω(N-p)}.

窗口保证 `m = N - p ≥ 2`，所以只有 `Ω(m) = 1`（素数）与 `Ω(m) = 2`
（半素数）两层。三种读数是：

* `oneTwoGenerating_coeff_one`、`oneTwoGenerating_derivative_zero`：
  `T^1` 系数（形式导数在 `0` 处的读数）是素数余项权重；
* `oneTwoGenerating_eval_one`：`G_N(1)` 是 `Ω ≤ 2` 的总权重；
* `oneTwoGenerating_eval_neg_one`：`G_N(-1)` 是半素数权重减素数权重。

因此

    primeWeight = (G_N(1) - G_N(-1)) / 2,

即 `two_mul_primeRemainderWeight`。由此得到奇偶判据

    G_N(1) ≥ L，|G_N(-1)| ≤ E  ⟹  primeWeight ≥ (L - E)/2,

即 `primeWeight_ge_of_parity_bounds`。这条判据把“无符号分布控制”
（`G_N(1)`）与“符号控制”（`G_N(-1)`）分开：前者可由筛法提供，后者需要
额外的乘法奇偶信息。`truncatedLiouvilleWeight_eq` 说明 `G_N(-1)` 正是
截断 Liouville 读数 `Σ_p w(p) 1_{Ω≤2} λ(N-p)`。

## 范围

本模块只含恒等式与实数的初等推论，不含任何解析估计。`L` 与 `E` 都是前提；
本模块不证明它们，也不声称正性无条件成立。`Li` 一类的解析输入不在此出现。
-/

namespace FormalDerivativeParity

open scoped BigOperators

/-- 截断生成多项式 `G_N(T) = Σ_p w(p) 1_{Ω(N-p)≤2} T^{Ω(N-p)}`。 -/
noncomputable def oneTwoGenerating (N : ℕ) (w : ℕ → ℝ) : Polynomial ℝ :=
  ∑ p ∈ goldbachWindow N,
    if omega (N - p) ≤ 2 then
      Polynomial.C (w p) * Polynomial.X ^ omega (N - p)
    else 0

/-- 截断 Liouville 读数：只在 `Ω(N-p) ≤ 2` 的余项上计入 `λ(N-p) = (-1)^Ω`。 -/
noncomputable def truncatedLiouvilleWeight (N : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ p ∈ goldbachWindow N,
    if omega (N - p) ≤ 2 then w p * (-1 : ℝ) ^ omega (N - p) else 0

/-- 多项式求值对有限和可加。 -/
theorem polynomial_eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

/-- 多项式系数对有限和可加。 -/
theorem polynomial_coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n :=
  map_sum (Polynomial.lcoeff ℝ n) f s

/-- `G_N(1) = oneTwoWeight`：所有 `Ω ≤ 2` 的余项总权重。 -/
theorem oneTwoGenerating_eval_one (N : ℕ) (w : ℕ → ℝ) :
    (oneTwoGenerating N w).eval 1 = oneTwoWeight N w := by
  classical
  unfold oneTwoGenerating oneTwoWeight
  rw [polynomial_eval_finset_sum]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hle : omega (N - p) ≤ 2
  · simp [hle]
  · simp [hle]

/-- `G_N(-1)` 就是截断 Liouville 读数。 -/
theorem oneTwoGenerating_eval_neg_one_eq_truncated (N : ℕ) (w : ℕ → ℝ) :
    (oneTwoGenerating N w).eval (-1) = truncatedLiouvilleWeight N w := by
  classical
  unfold oneTwoGenerating truncatedLiouvilleWeight
  rw [polynomial_eval_finset_sum]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hle : omega (N - p) ≤ 2
  · simp [hle]
  · simp [hle]

/-- 截断 Liouville 读数等于半素数权重减素数权重：`λ = -1` 在 `Ω = 1` 上，
`λ = +1` 在 `Ω = 2` 上。 -/
theorem truncatedLiouvilleWeight_eq (N : ℕ) (w : ℕ → ℝ) :
    truncatedLiouvilleWeight N w =
      semiprimeRemainderWeight N w - primeRemainderWeight N w := by
  classical
  unfold truncatedLiouvilleWeight semiprimeRemainderWeight primeRemainderWeight
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  rw [goldbachWindow, Finset.mem_filter, Finset.mem_range] at hp
  obtain ⟨hpN, -⟩ := hp
  have hm2 : 2 ≤ N - p := by omega
  have hpos : 0 < omega (N - p) := omega_pos_of_two_le hm2
  by_cases h1 : omega (N - p) = 1
  · have hp' : (N - p).Prime := omega_eq_one_iff.mp h1
    simp [h1, hp']
  · by_cases h2 : omega (N - p) = 2
    · have hp' : ¬ (N - p).Prime := by
        intro hpr
        have := omega_eq_one_iff.mpr hpr
        omega
      simp [h2, hp']
    · have hnle : ¬ omega (N - p) ≤ 2 := by omega
      have hp' : ¬ (N - p).Prime := by
        intro hpr
        have := omega_eq_one_iff.mpr hpr
        omega
      simp [hnle, h2, hp']

/-- `G_N(-1) = semiprimeWeight - primeWeight`。 -/
theorem oneTwoGenerating_eval_neg_one (N : ℕ) (w : ℕ → ℝ) :
    (oneTwoGenerating N w).eval (-1) =
      semiprimeRemainderWeight N w - primeRemainderWeight N w := by
  rw [oneTwoGenerating_eval_neg_one_eq_truncated, truncatedLiouvilleWeight_eq]

/-- `T^1` 系数是素数余项权重。 -/
theorem oneTwoGenerating_coeff_one (N : ℕ) (w : ℕ → ℝ) :
    (oneTwoGenerating N w).coeff 1 = primeRemainderWeight N w := by
  classical
  unfold oneTwoGenerating primeRemainderWeight
  rw [polynomial_coeff_finset_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [goldbachWindow, Finset.mem_filter, Finset.mem_range] at hp
  obtain ⟨hpN, -⟩ := hp
  have hm2 : 2 ≤ N - p := by omega
  have hpos : 0 < omega (N - p) := omega_pos_of_two_le hm2
  by_cases hle : omega (N - p) ≤ 2
  · rw [ite_eq_left hle, Polynomial.coeff_C_mul_X_pow]
    by_cases h1 : omega (N - p) = 1
    · have hp' : (N - p).Prime := omega_eq_one_iff.mp h1
      simp [h1, hp']
    · have hp' : ¬ (N - p).Prime := by
        intro hpr
        have := omega_eq_one_iff.mpr hpr
        omega
      have hne : ¬ (1 = omega (N - p)) := fun h => h1 h.symm
      simp [hne, hp']
  · rw [ite_eq_right hle]
    have hp' : ¬ (N - p).Prime := by
      intro hpr
      have := omega_eq_one_iff.mpr hpr
      omega
    simp [hp']

/-- **形式导数读数**：`(d/dT) G_N(T)` 在 `T = 0` 处的值等于 `T^1` 系数，
即素数余项权重。 -/
theorem oneTwoGenerating_derivative_zero (N : ℕ) (w : ℕ → ℝ) :
    (Polynomial.derivative (oneTwoGenerating N w)).eval 0 =
      primeRemainderWeight N w := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative,
    oneTwoGenerating_coeff_one]
  norm_num

/-- **目标系数读出**：`2 · primeWeight = G_N(1) - G_N(-1)`。 -/
theorem two_mul_primeRemainderWeight (N : ℕ) (w : ℕ → ℝ) :
    2 * primeRemainderWeight N w =
      (oneTwoGenerating N w).eval 1 - (oneTwoGenerating N w).eval (-1) := by
  rw [oneTwoGenerating_eval_one, oneTwoGenerating_eval_neg_one, oneTwoWeight_eq]
  ring

/-- **奇偶判据（生成函数形式）**：`G_N(1) ≥ L` 与 `|G_N(-1)| ≤ E`
推出 `primeWeight ≥ (L - E)/2`。 -/
theorem primeWeight_ge_of_parity_bounds (N : ℕ) (w : ℕ → ℝ) {L E : ℝ}
    (hL : L ≤ (oneTwoGenerating N w).eval 1)
    (hE : |(oneTwoGenerating N w).eval (-1)| ≤ E) :
    (L - E) / 2 ≤ primeRemainderWeight N w := by
  have htwo := two_mul_primeRemainderWeight N w
  have hupper : (oneTwoGenerating N w).eval (-1) ≤ E := (abs_le.mp hE).2
  linarith

/-- **奇偶判据（无符号与符号输入形式）**：`oneTwoWeight ≥ L` 与
`|semiprimeWeight - primeWeight| ≤ E` 推出 `primeWeight ≥ (L - E)/2`。 -/
theorem primeWeight_ge_of_liouville_bounds (N : ℕ) (w : ℕ → ℝ) {L E : ℝ}
    (hL : L ≤ oneTwoWeight N w)
    (hE : |semiprimeRemainderWeight N w - primeRemainderWeight N w| ≤ E) :
    (L - E) / 2 ≤ primeRemainderWeight N w := by
  apply primeWeight_ge_of_parity_bounds N w
  · rwa [oneTwoGenerating_eval_one]
  · rwa [oneTwoGenerating_eval_neg_one]

/-- **正性判据**：若符号读数的误差严格小于无符号下界，则素数余项权重为正。 -/
theorem primeWeight_pos_of_parity_gap (N : ℕ) (w : ℕ → ℝ) {L E : ℝ}
    (hL : L ≤ (oneTwoGenerating N w).eval 1)
    (hE : |(oneTwoGenerating N w).eval (-1)| ≤ E)
    (hgap : E < L) :
    0 < primeRemainderWeight N w := by
  have h := primeWeight_ge_of_parity_bounds N w hL hE
  linarith

end FormalDerivativeParity
