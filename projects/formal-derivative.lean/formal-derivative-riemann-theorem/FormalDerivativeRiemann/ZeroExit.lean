import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# 零点出口：有限域曲线局部因子的幂和读数

本文件只对照 02 §2 的有限域几何路线，不连接经典 `ζ` 的解析延拓或零点判据。

有限域曲线的局部因子写成乘性形式

`P(t) = ∏ᵢ (1 - αᵢ t)`，

零点位于 `t = αᵢ⁻¹`。它的对数导数

`-t P′(t) / P(t) = ∑ᵢ αᵢ t / (1 - αᵢ t)`

逐项展开为 `∑ₙ (∑ᵢ αᵢⁿ) tⁿ`：导数读到的是幂和 `∑ᵢ αᵢⁿ`，
而不是零点的模长本身。本文件在单个局部因子上把这条展开写成可检验的截断恒等式：

* `localFactor_mul_geomTrunc`：`(1 - αX) · ∑_{n≤N} αⁿ Xⁿ = 1 - α^{N+1} X^{N+1}`，
  即截断几何级数正是 `(1 - αX)⁻¹` 的 `N` 阶截断；
* `coeff_logDeriv_trunc`：`-X · (1 - αX)′ · (截断逆)` 的 `X^{m+1}` 系数恰为 `α^{m+1}`。

因此“导数读出幂和”这一步是纯代数的，不需要收敛或 Poisson 求和。

第二组结果说明尺寸界的来源是独立的权估计。对有限根族 `α : ι → ℂ`：

* `powerSum_norm_le`：若每个根的模长受 `R` 控制，则 `‖∑ αᵢⁿ‖ ≤ #ι · Rⁿ`；
* `powerSum_norm_le_sqrt`：取 `R = √q` 即有限域曲线假设 `|αᵢ| = √q` 给出的幂和界。

第三组是失败对照：

* `powerSum_paired_one`：两根 `a`、`-a` 的一阶幂和恒为零；
* `exists_paired_roots_large_first_moment_zero`：一阶幂和为零时根可以任意大，
  因此单个幂和（导数的单次读数）不给出模长界；
* `no_uniform_power_sum_bound`：不存在对所有根族一致的正幂和界；
* `weil_bound_not_automatic`：即使取边界 `√q`，也存在单根 `2√q` 使该界失败，
  说明 `|αᵢ| = √q` 是必须单独证明的输入，不能由导数结构自动得到。

缺失数据：多因子乘积的系数提取（Newton 恒等式）、完整级数收敛、Riemann–Hurwitz
与亏格估计、经典 `ζ` 的解析延拓与零点判据仍在项目之外。有限域界不能当作整数侧的证明。
-/

namespace FormalDerivativeRiemann

open Polynomial

/-! ## 单局部因子：截断逆与幂和 -/

/-- 有限域曲线的单个局部因子，写成乘性形式 `1 - α X`，零点位于 `X = α⁻¹`。 -/
noncomputable def localFactor (α : ℂ) : ℂ[X] :=
  1 - C α * X

/-- 截断几何级数 `∑_{n=0}^{N} αⁿ Xⁿ`，作为 `(1 - αX)⁻¹` 的 `N` 阶截断。 -/
noncomputable def geomTrunc (α : ℂ) (N : ℕ) : ℂ[X] :=
  ∑ n ∈ Finset.range (N + 1), C (α ^ n) * X ^ n

/-- `geomTrunc` 写成 `∑_{n≤N} (C α · X)ⁿ`。 -/
theorem geomTrunc_eq_sum_pow (α : ℂ) (N : ℕ) :
    geomTrunc α N = ∑ n ∈ Finset.range (N + 1), (C α * X) ^ n := by
  unfold geomTrunc
  refine Finset.sum_congr rfl ?_
  intro n _
  rw [mul_pow, ← C_pow]

/-- 截断逆恒等式：`(1 - αX) · ∑_{n≤N} αⁿ Xⁿ = 1 - α^{N+1} X^{N+1}`。 -/
theorem localFactor_mul_geomTrunc (α : ℂ) (N : ℕ) :
    localFactor α * geomTrunc α N = 1 - C (α ^ (N + 1)) * X ^ (N + 1) := by
  unfold localFactor
  rw [geomTrunc_eq_sum_pow]
  have hgeom :
      (1 - C α * X) * (∑ i ∈ Finset.range (N + 1), (C α * X) ^ i)
        = 1 - (C α * X) ^ (N + 1) := by
    have h := geom_sum_mul (C α * X) (N + 1)
    calc
      (1 - C α * X) * (∑ i ∈ Finset.range (N + 1), (C α * X) ^ i)
          = -((C α * X - 1) * (∑ i ∈ Finset.range (N + 1), (C α * X) ^ i)) := by
            ring
      _ = -((∑ i ∈ Finset.range (N + 1), (C α * X) ^ i) * (C α * X - 1)) := by
            rw [mul_comm]
      _ = -((C α * X) ^ (N + 1) - 1) := by rw [h]
      _ = 1 - (C α * X) ^ (N + 1) := by ring
  rw [hgeom, mul_pow, ← C_pow]

/-- 对数导数分子的截断展开：
`(C α · X) · ∑_{n≤N} (C α · X)ⁿ = ∑_{i≤N} C (α^{i+1}) · X^{i+1}`。 -/
theorem mul_geomTrunc_eq_sum (α : ℂ) (N : ℕ) :
    (C α * X) * geomTrunc α N
      = ∑ i ∈ Finset.range (N + 1), C (α ^ (i + 1)) * X ^ (i + 1) := by
  rw [geomTrunc_eq_sum_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [← pow_succ', mul_pow, ← C_pow]

/-- 导数读数：`-X · (1 - αX)′ · (截断逆)` 的 `X^{m+1}` 系数恰为幂和 `α^{m+1}`。 -/
theorem coeff_logDeriv_trunc (α : ℂ) (N m : ℕ) (hm : m < N + 1) :
    ((C α * X) * geomTrunc α N).coeff (m + 1) = α ^ (m + 1) := by
  rw [mul_geomTrunc_eq_sum]
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  have hsingle :
      ∑ i ∈ Finset.range (N + 1),
          (C (α ^ (i + 1)) * X ^ (i + 1) : ℂ[X]).coeff (m + 1)
        = (C (α ^ (m + 1)) * X ^ (m + 1) : ℂ[X]).coeff (m + 1) := by
    refine Finset.sum_eq_single m ?_ ?_
    · intro i _ hne
      have hne' : m + 1 ≠ i + 1 := by omega
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne', mul_zero]
    · intro hmem
      exact absurd (Finset.mem_range.mpr hm) hmem
  rw [hsingle, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self]
  simp

/-! ## 有限根族的幂和与尺寸界 -/

/-- 有限根族的 `n` 阶幂和 `∑ᵢ αᵢⁿ`。 -/
noncomputable def powerSum {ι : Type*} (s : Finset ι) (α : ι → ℂ) (n : ℕ) : ℂ :=
  ∑ i ∈ s, α i ^ n

/-- 若每个根的模长受 `R` 控制，则 `n` 阶幂和的模长受 `#s · Rⁿ` 控制。 -/
theorem powerSum_norm_le {ι : Type*} (s : Finset ι) (α : ι → ℂ) (n : ℕ) {R : ℝ}
    (h : ∀ i ∈ s, ‖α i‖ ≤ R) :
    ‖powerSum s α n‖ ≤ (s.card : ℝ) * R ^ n := by
  unfold powerSum
  calc
    ‖∑ i ∈ s, α i ^ n‖ ≤ ∑ i ∈ s, ‖α i ^ n‖ := norm_sum_le s _
    _ = ∑ i ∈ s, ‖α i‖ ^ n := by simp_rw [norm_pow]
    _ ≤ ∑ i ∈ s, R ^ n := by
          exact Finset.sum_le_sum fun i hi => pow_le_pow_left₀ (norm_nonneg _) (h i hi) n
    _ = (s.card : ℝ) * R ^ n := by simp [Finset.sum_const, nsmul_eq_mul]

/-- 有限域曲线假设 `|αᵢ| = √q` 给出的幂和界 `‖∑ αᵢⁿ‖ ≤ #s · (√q)ⁿ`。 -/
theorem powerSum_norm_le_sqrt {ι : Type*} (s : Finset ι) (α : ι → ℂ) (n : ℕ) {q : ℝ}
    (h : ∀ i ∈ s, ‖α i‖ ≤ Real.sqrt q) :
    ‖powerSum s α n‖ ≤ (s.card : ℝ) * (Real.sqrt q) ^ n :=
  powerSum_norm_le s α n h

/-! ## 失败对照：导数读数与尺寸界是两件事 -/

/-- 一对相反根 `a` 与 `-a`。 -/
def pairedRoots (a : ℂ) : Fin 2 → ℂ :=
  ![a, -a]

/-- 相反根族中每个根的模长都等于 `‖a‖`。 -/
theorem norm_pairedRoots (a : ℂ) (i : Fin 2) : ‖pairedRoots a i‖ = ‖a‖ := by
  fin_cases i <;> simp [pairedRoots, norm_neg]

/-- 相反根的一阶幂和恒为零，与模长无关。 -/
theorem powerSum_paired_one (a : ℂ) :
    powerSum Finset.univ (pairedRoots a) 1 = 0 := by
  simp [powerSum, pairedRoots, Fin.sum_univ_two]

/-- 一阶幂和为零时根可以任意大：单个幂和读数不给出模长界。 -/
theorem exists_paired_roots_large_first_moment_zero (R : ℝ) :
    ∃ α : Fin 2 → ℂ, (∀ i, R ≤ ‖α i‖) ∧ powerSum Finset.univ α 1 = 0 := by
  obtain ⟨a, ha⟩ : ∃ a : ℂ, R ≤ ‖a‖ := by
    refine ⟨((( |R| + 1 : ℝ)) : ℂ), ?_⟩
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have := le_abs_self R
    linarith
  refine ⟨pairedRoots a, ?_, powerSum_paired_one a⟩
  intro i
  rw [norm_pairedRoots]
  exact ha

/-- 不存在对所有根族一致的正幂和界。 -/
theorem no_uniform_power_sum_bound :
    ¬ ∃ B : ℝ, ∀ α : Fin 1 → ℂ, ‖powerSum Finset.univ α 1‖ ≤ B := by
  rintro ⟨B, hB⟩
  have h := hB (fun _ : Fin 1 => (((B + 1 : ℝ)) : ℂ))
  have hsum :
      powerSum Finset.univ (fun _ : Fin 1 => (((B + 1 : ℝ)) : ℂ)) 1
        = (((B + 1 : ℝ)) : ℂ) := by
    simp [powerSum]
  rw [hsum, Complex.norm_real, Real.norm_eq_abs] at h
  have h1 : B + 1 ≤ |B + 1| := le_abs_self (B + 1)
  linarith

/-- `|αᵢ| = √q` 不是导数结构的自动结论：单根 `2√q` 直接违反该界。 -/
theorem weil_bound_not_automatic (q : ℝ) (hq : 0 < q) :
    ∃ α : Fin 1 → ℂ,
      ¬ ‖powerSum Finset.univ α 1‖ ≤ (1 : ℝ) * Real.sqrt q := by
  refine ⟨fun _ : Fin 1 => (((2 * Real.sqrt q : ℝ)) : ℂ), ?_⟩
  have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hsum :
      powerSum Finset.univ (fun _ : Fin 1 => (((2 * Real.sqrt q : ℝ)) : ℂ)) 1
        = (((2 * Real.sqrt q : ℝ)) : ℂ) := by
    simp [powerSum]
  rw [hsum, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.sqrt q)]
  intro hle
  nlinarith [hsqrt_pos]

end FormalDerivativeRiemann
