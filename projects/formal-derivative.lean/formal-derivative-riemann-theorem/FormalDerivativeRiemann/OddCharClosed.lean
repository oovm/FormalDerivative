import FormalDerivativeRiemann.OddCharSplittingBias
import FormalDerivativeRiemann.QuadraticFamily

set_option maxHeartbeats 2000000
set_option autoImplicit false

/-!
# 一般奇特征基域：L 多项式闭合与临界线

`OddCharA1`、`OddCharA2`、`OddCharAn` 证明首一二点特征和
`A_0 = 1`、`A_1 = S_q`、`A_2 = q`、`A_n = 0 (n ≥ 3)`。本文件把这些系数组装成
由首一多项式实际定义的 L 函数

`L_Q(u) = Σ_n A_n u^n`，

并证明它恰是二次多项式 `L_Q(u) = 1 + S_q u + q u²`（与整族约定
`familyL q a u = 1 - a u + q u²` 相差 `a = -S_q`）。

由此得到：

* `LQ_root_normSq`：每个复零点满足 `‖u‖² = q⁻¹`；
* `LQ_critical_line`：若 `u = q^{-s}` 是零点，则 `Re s = 1/2`；
* `Naff_M_eq_card_sub_rho`：`q ≡ 1 (mod 4)` 时仿射点数精确公式
  `N_aff(q^j) = q^j - (ρ^j + ρ̄^j)`，`ρ = -J(ψ,η)`；
* `BQ_eq_supersingular`：`q ≡ 3 (mod 4)` 时 `E_j = B_j = -((i√q)^j + (-i√q)^j)`，
  并给出奇偶分支 `BQ_supersingular_odd`、`BQ_supersingular_even`。

判别式输入 `S_q² ≤ 4q` 来自 `Sq_sq_le`，无需再证。
-/

namespace FormalDerivativeRiemann

open Finset Polynomial
open scoped BigOperators

/-- 由首一多项式特征和定义的 L 函数 `L_Q(u) = Σ_n A_n u^n`。 -/
noncomputable def LQ (k : Type*) [Field k] [Fintype k] [DecidableEq k] (u : ℂ) : ℂ :=
  ∑' n : ℕ, AQ (chiQC k) n * u ^ n

section Closed

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

/-- **L 多项式闭合**：`L_Q(u) = 1 + S_q u + q u²`。 -/
theorem LQ_eq_poly (hk : ringChar k ≠ 2) (u : ℂ) :
    LQ k u = 1 + (Sq k : ℂ) * u + (Fintype.card k : ℂ) * u ^ 2 := by
  unfold LQ
  rw [tsum_eq_sum (s := Finset.range 3) (fun n hn => by
    have h3 : 3 ≤ n := by
      simpa only [Finset.mem_range, not_lt] using hn
    rw [AQ_eq_zero hk n h3, zero_mul])]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, AQ_zero, AQ_one, AQ_two hk,
    pow_zero, pow_one, pow_two, one_mul, zero_add]

/-- 与整族二次约定对齐：`L_Q(u) = familyL q (-S_q) u`。 -/
theorem LQ_eq_familyL (hk : ringChar k ≠ 2) (u : ℂ) :
    LQ k u = familyL (Fintype.card k : ℝ) (-(Sq k : ℝ)) u := by
  rw [LQ_eq_poly hk u]
  unfold familyL
  push_cast
  ring

/-- **零点模长**：`L_Q` 的每个复零点满足 `‖u‖² = q⁻¹`。 -/
theorem LQ_root_normSq (hk : ringChar k ≠ 2) {u : ℂ} (hu : LQ k u = 0) :
    ‖u‖ ^ 2 = (Fintype.card k : ℝ)⁻¹ := by
  have hq : (0 : ℝ) < (Fintype.card k : ℝ) := by exact_mod_cast Fintype.card_pos
  have hsq : ((Sq k : ℤ) : ℝ) ^ 2 ≤ 4 * (Fintype.card k : ℝ) := by
    have h := Sq_sq_le (F := k) hk
    exact_mod_cast h
  have ha : (-(Sq k : ℝ)) ^ 2 ≤ 4 * (Fintype.card k : ℝ) := by
    rw [neg_sq]
    exact hsq
  rw [LQ_eq_familyL hk u] at hu
  exact familyL_root_normSq hq ha hu

/-- **临界线**：若 `u = q^{-s}` 是 `L_Q` 的零点，则 `Re s = 1/2`。 -/
theorem LQ_critical_line (hk : ringChar k ≠ 2) {s : ℂ}
    (h : LQ k ((Fintype.card k : ℂ) ^ (-s)) = 0) : s.re = 1 / 2 := by
  have hq : (1 : ℝ) < (Fintype.card k : ℝ) := by
    exact_mod_cast Fintype.one_lt_card
  have hsq : ((Sq k : ℤ) : ℝ) ^ 2 ≤ 4 * (Fintype.card k : ℝ) := by
    have h' := Sq_sq_le (F := k) hk
    exact_mod_cast h'
  have ha : (-(Sq k : ℝ)) ^ 2 ≤ 4 * (Fintype.card k : ℝ) := by
    rw [neg_sq]
    exact hsq
  have hpoly := LQ_eq_familyL hk ((Fintype.card k : ℂ) ^ (-s))
  rw [hpoly] at h
  exact familyL_critical_line hq ha h rfl

end Closed

/-! ## 精确公式的两个分支 -/

section Exact

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

/-- **超奇异分支精确公式**（`q ≡ 3 (mod 4)`）：
`E_j = B_j = -((i√q)^j + (-i√q)^j)`。 -/
theorem BQ_eq_supersingular (hk : ringChar k ≠ 2) (h4 : Fintype.card k % 4 = 3)
    (j : ℕ) (hj : 1 ≤ j) :
    BQ (chiQC k) j
      = -((Complex.I * ((Real.sqrt (Fintype.card k : ℝ) : ℝ) : ℂ)) ^ j
          + (-(Complex.I * ((Real.sqrt (Fintype.card k : ℝ) : ℝ) : ℂ))) ^ j) := by
  have hsq : Sq k = 0 := Sq_eq_zero_of_mod_four_three h4
  set ρ : ℂ := Complex.I * ((Real.sqrt (Fintype.card k : ℝ) : ℝ) : ℂ) with hρdef
  have hqpos : (0 : ℝ) ≤ (Fintype.card k : ℝ) := by positivity
  have hρ2 : ρ ^ 2 = -((Fintype.card k : ℝ) : ℂ) := by
    have hI2 : Complex.I ^ 2 = (-1 : ℂ) := by rw [pow_two, Complex.I_mul_I]
    have hsq' : (((Real.sqrt (Fintype.card k : ℝ)) : ℝ) : ℂ) ^ 2
        = ((Fintype.card k : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hqpos]
    rw [hρdef, mul_pow, hI2, hsq']
    ring
  have hroot : ρ ^ 2 + ((Sq k : ℤ) : ℂ) * ρ + (Fintype.card k : ℂ) = 0 := by
    rw [hsq, hρ2]
    push_cast
    ring
  have hzero : ((Sq k : ℤ) : ℂ) = 0 := by
    rw [hsq]
    norm_num
  have h := BQ_closed_form (k := k) hk hroot j hj
  rw [hzero, neg_zero, zero_sub] at h
  simpa [hρdef] using h

/-- 超奇异分支中 `j` 为奇数时 `E_j = B_j = 0`。 -/
theorem BQ_supersingular_odd (hk : ringChar k ≠ 2) (h4 : Fintype.card k % 4 = 3)
    {j : ℕ} (hj : 1 ≤ j) (hodd : ¬ 2 ∣ j) : BQ (chiQC k) j = 0 := by
  rw [BQ_eq_supersingular hk h4 j hj]
  have hodd' : Odd j := Nat.not_even_iff_odd.mp (by
    simpa [even_iff_two_dvd] using hodd)
  set s : ℂ := ((Real.sqrt (Fintype.card k : ℝ) : ℝ) : ℂ) with hs
  have hneg : (-(Complex.I * s)) = (-1) * (Complex.I * s) := by ring
  rw [hneg]
  simp only [mul_pow, hodd'.neg_one_pow]
  ring

/-- 超奇异分支中 `j` 为偶数时 `E_j = B_j = -2·(-1)^{j/2}·q^{j/2}`。 -/
theorem BQ_supersingular_even (hk : ringChar k ≠ 2) (h4 : Fintype.card k % 4 = 3)
    {j : ℕ} (hj : 1 ≤ j) (heven : 2 ∣ j) :
    BQ (chiQC k) j
      = -2 * (-1 : ℂ) ^ (j / 2)
          * ((Real.sqrt (Fintype.card k : ℝ) : ℝ) : ℂ) ^ j := by
  obtain ⟨m, rfl⟩ := heven
  have hjm : 2 * m / 2 = m := by omega
  rw [hjm, BQ_eq_supersingular hk h4 (2 * m) hj]
  set s : ℂ := ((Real.sqrt (Fintype.card k : ℝ) : ℝ) : ℂ) with hs
  have hI : Complex.I ^ (2 * m) = (-1 : ℂ) ^ m := by
    rw [pow_mul, pow_two, Complex.I_mul_I]
  have hpow : (Complex.I * s) ^ (2 * m) = (-1 : ℂ) ^ m * s ^ (2 * m) := by
    rw [mul_pow, hI]
  have hneg : (-(Complex.I * s)) ^ (2 * m) = (Complex.I * s) ^ (2 * m) := by
    have h1 : (-(Complex.I * s)) = (-1) * (Complex.I * s) := by ring
    rw [h1, mul_pow, Even.neg_one_pow (show Even (2 * m) from ⟨m, by ring⟩), one_mul]
  rw [hneg, hpow]
  ring

section Affine

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [Algebra k K]

/-- **`q ≡ 1 (mod 4)` 的仿射点数精确公式**：
`N_aff(q^j) = q^j - (ρ^j + ρ̄^j)`，`ρ = -J(ψ,η)`。 -/
theorem Naff_M_eq_card_sub_rho (j : ℕ) (hj : 1 ≤ j) (hk : ringChar k ≠ 2)
    (h4 : 4 ∣ Fintype.card k - 1) (hcard : Fintype.card K = Fintype.card k ^ j) :
    ((Finset.univ.filter
        (fun p : K × K => p.2 ^ 2 = p.1 * (p.1 - 1) * (p.1 - 2))).card : ℂ)
      = (Fintype.card K : ℂ) - (rho k h4 ^ j + ((starRingEnd ℂ) (rho k h4)) ^ j) := by
  have h := Naff_M_sub_card_eq_BQ (k := k) (K := K) j hj hk hcard
  rw [BQ_eq_rho (F := k) hk h4 j hj] at h
  rw [Int.cast_sub, Int.cast_natCast] at h
  linear_combination h

end Affine

end Exact

end FormalDerivativeRiemann
