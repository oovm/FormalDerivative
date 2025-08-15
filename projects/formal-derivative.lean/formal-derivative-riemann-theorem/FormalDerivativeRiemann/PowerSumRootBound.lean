import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

set_option maxHeartbeats 1000000
set_option autoImplicit false

/-!
# 幂和增长 ⇒ 根的模长上界

设 `α : ι → ℂ` 是有限族（亏格 `g` 曲线的 L 多项式的逆根），若幂和
`S_n = Σ_i α_i^n` 满足一致增长界 `‖S_n‖ ≤ C (√Q)^n`（`n ≥ 1`），
则每个 `‖α_i‖ ≤ √Q`。这是把 Bombieri 型整塔一致界转成
“逆根模长 ≤ √q”的标准一步。

证明用几何部分和的 Cesàro 平均。取模长最大的 `i₀`，令 `R = ‖α_{i₀}‖`，
设 `R > √Q`（否则已证）。则对每个 `N`，平均

`A_N = (1/N) Σ_{n<N} S_n / α_{i₀}^n = Σ_j (1/N) Σ_{n<N} (α_j/α_{i₀})^n`

有两组互相矛盾的估计：

* 上界（增长界）：`‖A_N‖ ≤ max (#ι, C) / (N (1 − √Q/R))`；
* 下界（几何部分和 `‖Σ_{n<N} z^n‖ ≤ 2/‖1−z‖`，`z = 1` 的项恰为 `1`）：
  `‖A_N‖ ≥ 1 − M/N`。

`N` 充分大时矛盾。偶数层版本见文末。
-/

namespace FormalDerivativeRiemann

open Finset
open scoped BigOperators

/-- 单位圆盘上（除 `z = 1` 外）几何部分和的一致界：
`‖Σ_{n<N} z^n‖ ≤ 2/‖1−z‖`（`‖z‖ ≤ 1`、`z ≠ 1`）。 -/
theorem norm_sum_range_geom_le {z : ℂ} (hz : z ≠ 1) (hzn : ‖z‖ ≤ 1) (N : ℕ) :
    ‖∑ n ∈ Finset.range N, z ^ n‖ ≤ 2 / ‖1 - z‖ := by
  have hz1 : 0 < ‖1 - z‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hz))
  have hgm : (∑ n ∈ Finset.range N, z ^ n) * (z - 1) = z ^ N - 1 := geom_sum_mul z N
  have hnorm : ‖∑ n ∈ Finset.range N, z ^ n‖ * ‖1 - z‖ = ‖z ^ N - 1‖ := by
    have h1 : (∑ n ∈ Finset.range N, z ^ n) * (1 - z) = -(z ^ N - 1) := by
      linear_combination -hgm
    rw [← norm_mul, h1, norm_neg]
  have hzN : ‖z ^ N - 1‖ ≤ 2 := by
    have h1 : ‖z ^ N‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg z) hzn
    calc ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by rw [norm_one]; linarith
      _ = 2 := by norm_num
  rw [le_div_iff₀ hz1]
  linarith [hnorm, hzN]

/-- **幂和增长 ⇒ 根模长上界**：若 `‖Σ_i α_i^n‖ ≤ C (√Q)^n` 对一切 `n ≥ 1`
成立，则每个 `‖α_i‖ ≤ √Q`。 -/
theorem norm_le_sqrt_of_powerSum_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    {α : ι → ℂ} {C Q : ℝ} (hC : 0 ≤ C) (hQ : 0 ≤ Q)
    (hS : ∀ n : ℕ, 1 ≤ n → ‖∑ i, α i ^ n‖ ≤ C * Real.sqrt Q ^ n) :
    ∀ i, ‖α i‖ ≤ Real.sqrt Q := by
  classical
  obtain ⟨i₀, -, hmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset ι) (fun i => ‖α i‖) Finset.univ_nonempty
  have hmax' : ∀ i, ‖α i‖ ≤ ‖α i₀‖ := fun i => hmax i (Finset.mem_univ i)
  intro i
  refine le_of_not_gt ?_
  intro hi
  -- 最大模 `R = ‖α_{i₀}‖` 严格超过 `√Q`
  set R := ‖α i₀‖ with hRdef
  have hR : Real.sqrt Q < R := lt_of_lt_of_le hi (hmax' i)
  have hsQ : 0 ≤ Real.sqrt Q := Real.sqrt_nonneg Q
  have hRpos : 0 < R := lt_of_le_of_lt hsQ hR
  have hα0 : α i₀ ≠ 0 := by
    rintro h
    rw [h, norm_zero] at hRdef
    linarith
  set ρ := Real.sqrt Q / R with hρdef
  have hρlt : ρ < 1 := by
    rw [hρdef, div_lt_one hRpos]
    exact hR
  have hρ0 : 0 ≤ ρ := div_nonneg hsQ hRpos.le
  have h1ρ : 0 < 1 - ρ := by linarith
  -- 归一化的逆根 `z_j = α_j / α_{i₀}`
  set z : ι → ℂ := fun j => α j / α i₀ with hzdef
  have hzval : ∀ j, z j = α j / α i₀ := fun _ => rfl
  have hznorm : ∀ j, ‖z j‖ ≤ 1 := by
    intro j
    rw [hzval j, norm_div, div_le_one hRpos]
    exact hmax' j
  have hzi₀ : z i₀ = 1 := by
    rw [hzval i₀, div_self hα0]
  have hzpow : ∀ n : ℕ, (∑ j, α j ^ n) / α i₀ ^ n = ∑ j, z j ^ n := by
    intro n
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by rw [hzval j, div_pow]
  -- 单个幂和的增长界
  have hterm : ∀ n : ℕ, 1 ≤ n → ‖∑ j, z j ^ n‖ ≤ C * ρ ^ n := by
    intro n hn
    have h1 : ‖∑ j, z j ^ n‖ = ‖∑ j, α j ^ n‖ / R ^ n := by
      rw [← hzpow n, norm_div, norm_pow, hRdef]
    rw [h1]
    have hb := hS n hn
    have h2 : (Real.sqrt Q) ^ n / R ^ n = ρ ^ n := by
      rw [hρdef, div_pow]
    calc ‖∑ j, α j ^ n‖ / R ^ n ≤ C * (Real.sqrt Q) ^ n / R ^ n :=
          div_le_div_of_nonneg_right hb (by positivity)
      _ = C * ρ ^ n := by rw [mul_div_assoc, h2]
  -- `n = 0` 的幂和是基数，用 `C' = max (#ι) C` 统一
  set C' := max (Fintype.card ι : ℝ) C with hC'def
  have hC' : 0 ≤ C' := le_trans (Nat.cast_nonneg _) (le_max_left _ _)
  have hCC' : C ≤ C' := le_max_right _ _
  have hterm' : ∀ n : ℕ, ‖∑ j, z j ^ n‖ ≤ C' * ρ ^ n := by
    intro n
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      have hcard : ∑ j : ι, z j ^ 0 = ((Fintype.card ι : ℝ) : ℂ) := by simp
      have hnorm : ‖∑ j : ι, z j ^ 0‖ = (Fintype.card ι : ℝ) := by
        rw [hcard, Complex.norm_real, Real.norm_eq_abs, Nat.abs_cast]
      rw [hnorm, pow_zero, mul_one]
      exact le_max_left _ _
    · exact (hterm n hpos).trans
        (mul_le_mul_of_nonneg_right hCC' (pow_nonneg hρ0 n))
  -- 几何和界
  have hgeo : ∀ N : ℕ, (∑ n ∈ Finset.range N, ρ ^ n) ≤ 1 / (1 - ρ) := by
    intro N
    have hsum : Summable (fun n : ℕ => ρ ^ n) := summable_geometric_of_lt_one hρ0 hρlt
    have hle : (∑ n ∈ Finset.range N, ρ ^ n) ≤ ∑' n : ℕ, ρ ^ n :=
      hsum.sum_le_tsum (Finset.range N) (fun n _ => pow_nonneg hρ0 n)
    rw [tsum_geometric_of_lt_one hρ0 hρlt] at hle
    simpa [one_div] using hle
  -- `z = 1` 的指标集（每个恰贡献 `1`）
  set T := Finset.univ.filter (fun j => z j ≠ 1) with hT
  set M := ∑ j ∈ T, 2 / ‖1 - z j‖ with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun j _ => by positivity
  have hcard_compl : 1 ≤ (Finset.univ.filter (fun j => ¬ (z j ≠ 1))).card := by
    have hmem : i₀ ∈ Finset.univ.filter (fun j => ¬ (z j ≠ 1)) := by
      simp [hzi₀]
    exact Finset.card_pos.mpr ⟨i₀, hmem⟩
  -- 平均：上界
  have hupper : ∀ N : ℕ, 1 ≤ N →
      ‖(1 / (N : ℂ)) * ∑ n ∈ Finset.range N, (∑ j, α j ^ n) / α i₀ ^ n‖
        ≤ C' / ((N : ℝ) * (1 - ρ)) := by
    intro N hN
    rw [norm_mul, norm_div, norm_one, norm_natCast]
    have hsum : ‖∑ n ∈ Finset.range N, (∑ j, α j ^ n) / α i₀ ^ n‖
        ≤ C' * (1 / (1 - ρ)) := by
      calc ‖∑ n ∈ Finset.range N, (∑ j, α j ^ n) / α i₀ ^ n‖
          ≤ ∑ n ∈ Finset.range N, ‖(∑ j, α j ^ n) / α i₀ ^ n‖ := norm_sum_le _ _
        _ = ∑ n ∈ Finset.range N, ‖∑ j, z j ^ n‖ :=
            Finset.sum_congr rfl fun n _ => by rw [hzpow]
        _ ≤ ∑ n ∈ Finset.range N, C' * ρ ^ n :=
            Finset.sum_le_sum fun n _ => hterm' n
        _ = C' * ∑ n ∈ Finset.range N, ρ ^ n := by rw [Finset.mul_sum]
        _ ≤ C' * (1 / (1 - ρ)) :=
            mul_le_mul_of_nonneg_left (hgeo N) hC'
    calc (1 / (N : ℝ)) * ‖∑ n ∈ Finset.range N, (∑ j, α j ^ n) / α i₀ ^ n‖
        ≤ (1 / (N : ℝ)) * (C' * (1 / (1 - ρ))) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = C' / ((N : ℝ) * (1 - ρ)) := by
          field_simp
  -- 平均：下界
  have hlower : ∀ N : ℕ, 1 ≤ N →
      ‖(1 / (N : ℂ)) * ∑ n ∈ Finset.range N, (∑ j, α j ^ n) / α i₀ ^ n‖
        ≥ 1 - M / (N : ℝ) := by
    intro N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hNne : (N : ℂ) ≠ 0 := by
      have h : N ≠ 0 := by omega
      exact_mod_cast h
    have hexp : (1 / (N : ℂ)) * ∑ n ∈ Finset.range N, (∑ j, α j ^ n) / α i₀ ^ n
        = ∑ j, (1 / (N : ℂ)) * ∑ n ∈ Finset.range N, z j ^ n := by
      simp only [hzpow, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hexp,
      ← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset ι))
        (p := fun j => z j ≠ 1)]
    -- `z = 1` 的部分恰为基数 `≥ 1`
    have hone : ∑ j ∈ Finset.univ.filter (fun j => ¬ (z j ≠ 1)),
        (1 / (N : ℂ)) * ∑ n ∈ Finset.range N, z j ^ n
        = ((Finset.univ.filter (fun j => ¬ (z j ≠ 1))).card : ℂ) := by
      have hstep : ∀ j ∈ Finset.univ.filter (fun j => ¬ (z j ≠ 1)),
          (1 / (N : ℂ)) * ∑ n ∈ Finset.range N, z j ^ n = 1 := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
        rw [hj]
        simp only [one_pow]
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp
      rw [Finset.sum_congr rfl hstep]
      simp
    -- 其余部分用几何界
    have hrest : ‖∑ j ∈ Finset.univ.filter (fun j => z j ≠ 1),
        (1 / (N : ℂ)) * ∑ n ∈ Finset.range N, z j ^ n‖ ≤ M / (N : ℝ) := by
      calc ‖∑ j ∈ Finset.univ.filter (fun j => z j ≠ 1),
            (1 / (N : ℂ)) * ∑ n ∈ Finset.range N, z j ^ n‖
          ≤ ∑ j ∈ Finset.univ.filter (fun j => z j ≠ 1),
              ‖(1 / (N : ℂ)) * ∑ n ∈ Finset.range N, z j ^ n‖ := norm_sum_le _ _
        _ = ∑ j ∈ Finset.univ.filter (fun j => z j ≠ 1),
              (1 / (N : ℝ)) * ‖∑ n ∈ Finset.range N, z j ^ n‖ := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [norm_mul, norm_div, norm_one, norm_natCast]
        _ ≤ ∑ j ∈ Finset.univ.filter (fun j => z j ≠ 1),
              (1 / (N : ℝ)) * (2 / ‖1 - z j‖) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hzj : z j ≠ 1 := (Finset.mem_filter.mp hj).2
            exact mul_le_mul_of_nonneg_left
              (norm_sum_range_geom_le hzj (hznorm j) N) (by positivity)
        _ = (1 / (N : ℝ)) * M := by
            rw [← hT, hM, Finset.mul_sum]
        _ = M / (N : ℝ) := by ring
    -- 反向三角不等式
    have hBnorm : ‖∑ j ∈ Finset.univ.filter (fun j => ¬ (z j ≠ 1)),
        (1 / (N : ℂ)) * ∑ n ∈ Finset.range N, z j ^ n‖
        = ((Finset.univ.filter (fun j => ¬ (z j ≠ 1))).card : ℝ) := by
      rw [hone, norm_natCast]
    have hcardc : (1 : ℝ) ≤ ((Finset.univ.filter (fun j => ¬ (z j ≠ 1))).card : ℝ) := by
      exact_mod_cast hcard_compl
    have hrev : ‖∑ j ∈ Finset.univ.filter (fun j => ¬ (z j ≠ 1)),
          (1 / (N : ℂ)) * ∑ n ∈ Finset.range N, z j ^ n‖
        ≤ ‖∑ j ∈ Finset.univ.filter (fun j => z j ≠ 1),
            (1 / (N : ℂ)) * ∑ n ∈ Finset.range N, z j ^ n
          + ∑ j ∈ Finset.univ.filter (fun j => ¬ (z j ≠ 1)),
            (1 / (N : ℂ)) * ∑ n ∈ Finset.range N, z j ^ n‖
        + ‖∑ j ∈ Finset.univ.filter (fun j => z j ≠ 1),
            (1 / (N : ℂ)) * ∑ n ∈ Finset.range N, z j ^ n‖ := by
      have h := norm_add_le
        ((∑ j ∈ Finset.univ.filter (fun j => z j ≠ 1),
            (1 / (N : ℂ)) * ∑ n ∈ Finset.range N, z j ^ n)
          + ∑ j ∈ Finset.univ.filter (fun j => ¬ (z j ≠ 1)),
            (1 / (N : ℂ)) * ∑ n ∈ Finset.range N, z j ^ n)
        (-∑ j ∈ Finset.univ.filter (fun j => z j ≠ 1),
            (1 / (N : ℂ)) * ∑ n ∈ Finset.range N, z j ^ n)
      rw [show (∑ j ∈ Finset.univ.filter (fun j => z j ≠ 1),
            (1 / (N : ℂ)) * ∑ n ∈ Finset.range N, z j ^ n)
          + ∑ j ∈ Finset.univ.filter (fun j => ¬ (z j ≠ 1)),
            (1 / (N : ℂ)) * ∑ n ∈ Finset.range N, z j ^ n
          + -∑ j ∈ Finset.univ.filter (fun j => z j ≠ 1),
            (1 / (N : ℂ)) * ∑ n ∈ Finset.range N, z j ^ n
          = ∑ j ∈ Finset.univ.filter (fun j => ¬ (z j ≠ 1)),
            (1 / (N : ℂ)) * ∑ n ∈ Finset.range N, z j ^ n from by abel,
        norm_neg] at h
      exact h
    linarith [hBnorm, hcardc, hrev, hrest]

  -- 取充分大的 `N` 得矛盾
  obtain ⟨N, hNbig⟩ := exists_nat_gt (max (2 * M) (2 * C' / (1 - ρ)))
  have hN1 : 1 ≤ N := by
    have h2M : (0 : ℝ) ≤ 2 * M := by linarith
    have hpos : (0 : ℝ) < (N : ℝ) :=
      lt_of_le_of_lt (le_trans h2M (le_max_left _ _)) hNbig
    have hpos' : (0 : ℕ) < N := by exact_mod_cast hpos
    omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hub := hupper N hN1
  have hlb := hlower N hN1
  have hden : (0 : ℝ) < (N : ℝ) * (1 - ρ) := by positivity
  have hupper' : C' / ((N : ℝ) * (1 - ρ)) < 1 / 2 := by
    rw [div_lt_iff₀ hden]
    have h2 : 2 * C' / (1 - ρ) < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hNbig
    rw [div_lt_iff₀ h1ρ] at h2
    linarith
  have hlower' : 1 / 2 < 1 - M / (N : ℝ) := by
    have h2 : 2 * M < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hNbig
    have h3 : M / (N : ℝ) < 1 / 2 := by
      rw [div_lt_iff₀ hNpos]
      linarith
    linarith
  linarith [hub, hlb, hupper', hlower']

/-- **偶数层幂和增长 ⇒ 根模长上界**：只需偶数层 `‖Σ_i (α_i²)^s‖ ≤ C Q^s`
（`s ≥ 1`）即可推出 `‖α_i‖ ≤ √Q`。 -/
theorem norm_le_sqrt_of_even_powerSum_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    {α : ι → ℂ} {C Q : ℝ} (hC : 0 ≤ C) (hQ : 0 ≤ Q)
    (hS : ∀ s : ℕ, 1 ≤ s → ‖∑ i, (α i ^ 2) ^ s‖ ≤ C * Q ^ s) :
    ∀ i, ‖α i‖ ≤ Real.sqrt Q := by
  have hQ2 : 0 ≤ Q ^ 2 := by positivity
  have hsqrt : Real.sqrt (Q ^ 2) = Q := Real.sqrt_sq hQ
  have hmain := norm_le_sqrt_of_powerSum_bound (α := fun i => α i ^ 2) (Q := Q ^ 2)
    hC hQ2 (fun n hn => by rw [hsqrt]; exact hS n hn)
  intro i
  have h := hmain i
  rw [hsqrt, norm_pow] at h
  calc ‖α i‖ = Real.sqrt (‖α i‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt Q := Real.sqrt_le_sqrt h

/-! ## 阈值形式：幂和界只需从某一层起成立 -/

/-- `√(x^n) = (√x)^n`（`x ≥ 0`）。 -/
theorem sqrt_pow_nat {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : Real.sqrt (x ^ n) = Real.sqrt x ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Real.sqrt_mul (pow_nonneg hx k) x, ih, pow_succ]

/-- **最终一致的幂和增长 ⇒ 根模长上界**：只需对 `n ≥ N₀`（`N₀ ≥ 1`）有界。
证明把 `α^N₀` 当作新的根族，把阈值挪回原生定理。 -/
theorem norm_le_sqrt_of_eventual_powerSum_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    {α : ι → ℂ} {C Q : ℝ} {N₀ : ℕ} (hN₀ : 1 ≤ N₀) (hC : 0 ≤ C) (hQ : 0 ≤ Q)
    (hS : ∀ n : ℕ, N₀ ≤ n → ‖∑ i, α i ^ n‖ ≤ C * Real.sqrt Q ^ n) :
    ∀ i, ‖α i‖ ≤ Real.sqrt Q := by
  have hQN : (0 : ℝ) ≤ Q ^ N₀ := by positivity
  have hsqrtN : Real.sqrt (Q ^ N₀) = Real.sqrt Q ^ N₀ := sqrt_pow_nat hQ N₀
  have hmain := norm_le_sqrt_of_powerSum_bound (α := fun i => α i ^ N₀) (C := C)
    (Q := Q ^ N₀) hC hQN (fun n hn => by
      have hle : N₀ ≤ N₀ * n := by
        calc N₀ = N₀ * 1 := (Nat.mul_one N₀).symm
          _ ≤ N₀ * n := Nat.mul_le_mul_left N₀ hn
      have hb := hS (N₀ * n) hle
      calc ‖∑ i, (α i ^ N₀) ^ n‖ = ‖∑ i, α i ^ (N₀ * n)‖ := by
            congr 1
            exact Finset.sum_congr rfl fun i _ => (pow_mul _ _ _).symm
        _ ≤ C * Real.sqrt Q ^ (N₀ * n) := hb
        _ = C * Real.sqrt (Q ^ N₀) ^ n := by rw [hsqrtN, pow_mul])
  intro i
  have h := hmain i
  rw [hsqrtN, norm_pow] at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.sqrt_nonneg Q) (by omega)).mp h

/-- **最终一致的偶数层幂和增长 ⇒ 根模长上界**：只需 `s ≥ S`（`S ≥ 1`）。 -/
theorem norm_le_sqrt_of_eventual_even_powerSum_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    {α : ι → ℂ} {C Q : ℝ} {S : ℕ} (hS1 : 1 ≤ S) (hC : 0 ≤ C) (hQ : 0 ≤ Q)
    (hS : ∀ s : ℕ, S ≤ s → ‖∑ i, (α i ^ 2) ^ s‖ ≤ C * Q ^ s) :
    ∀ i, ‖α i‖ ≤ Real.sqrt Q := by
  have hQ2 : 0 ≤ Q ^ 2 := by positivity
  have hsqrt : Real.sqrt (Q ^ 2) = Q := Real.sqrt_sq hQ
  have hmain := norm_le_sqrt_of_eventual_powerSum_bound (α := fun i => α i ^ 2)
    (Q := Q ^ 2) (N₀ := S) hS1 hC hQ2 (fun n hn => by rw [hsqrt]; exact hS n hn)
  intro i
  have h := hmain i
  rw [hsqrt, norm_pow] at h
  calc ‖α i‖ = Real.sqrt (‖α i‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt Q := Real.sqrt_le_sqrt h

end FormalDerivativeRiemann
