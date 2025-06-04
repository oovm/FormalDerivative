import FormalDerivativeSchanuel.SixExponentials.DetUpperBound
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.Order.Chebyshev

/-!
# 六指数定理：阶乘和对数的二次下界

第三十一个逻辑块：给出第 3.3 步上界中的关键分析估计

\[
\sum_{k<N}\log k!\ \ge\ \frac{N^2}{2}\log N-2N^2\qquad(N\ge 2).
\]

证明组合三件事：

* Mathlib 的 Stirling 下界 `Stirling.le_log_factorial_stirling`，逐项给出
  \(\log k!\ge k\log k-k\)；
* Chebyshev 求和不等式，把 \(\sum_{k<N}k\log k\) 与
  \((\sum_{k<N}k)(\sum_{k<N}\log k)\) 相比较；
* \(\sum_{k<N}\log k=\log(N-1)!\) 的初等恒等式。

负主项正是 \(\frac12N^2\log N\)，这是第 3.4 步与长度 \(N=D^2\) 的 Vandermonde
因子相减后得到负幂 \(\frac16D^4\log D\) 的来源。
-/

open Finset

namespace FormalDerivativeSchanuel
namespace SixExponentials

/-- `log x ≤ x / 2`（`x ≥ 2`）；由 `log x = 2 log √x ≤ 2(√x - 1)` 得到。 -/
theorem log_le_half {x : ℝ} (hx : 2 ≤ x) : Real.log x ≤ x / 2 := by
  have hx0 : (0 : ℝ) < x := by linarith
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 :=
    Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx0)
  have h2 : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt hx0.le
  have h3 : 2 * Real.sqrt x - 2 ≤ x / 2 := by
    nlinarith [Real.sq_sqrt hx0.le, Real.sqrt_nonneg x, sq_nonneg (Real.sqrt x - 2)]
  linarith

/-- `k!` 的对数不低于 `k log k - k`（`k ≥ 1`）。 -/
theorem log_factorial_ge {k : ℕ} (hk : k ≠ 0) :
    (k : ℝ) * Real.log k - k ≤ Real.log (Nat.factorial k : ℝ) := by
  have hstir := Stirling.le_log_factorial_stirling hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
  have hlog : 0 ≤ Real.log (k : ℝ) / 2 :=
    div_nonneg (Real.log_nonneg hk1) (by norm_num)
  have h2pi : 0 ≤ Real.log (2 * Real.pi) / 2 := by
    apply div_nonneg _ (by norm_num)
    exact Real.log_nonneg (by nlinarith [Real.pi_gt_three])
  linarith

/-- `∑_{k<N} log k = log (N-1)!`。 -/
theorem sum_log_fin (N : ℕ) :
    (∑ k : Fin N, Real.log (k : ℝ)) = Real.log (Nat.factorial (N - 1) : ℝ) := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h
    simp
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [Fin.sum_univ_eq_sum_range (fun i => Real.log (i : ℝ)) (M + 1)]
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, Real.log_zero, add_zero, Nat.add_sub_cancel]
  have h := Real.sum_log_add_one_eq_log_factorial M
  simpa only [Nat.cast_add, Nat.cast_one] using h

/-- Chebyshev 求和不等式：加权对数和不低于均值的乘积。 -/
theorem sum_mul_log_ge {N : ℕ} (hN : 0 < N) :
    ((N : ℝ) - 1) / 2 * Real.log (Nat.factorial (N - 1) : ℝ) ≤
      ∑ k : Fin N, (k : ℝ) * Real.log (k : ℝ) := by
  have hmono : Monovary (fun k : Fin N => (k : ℝ)) (fun k : Fin N => Real.log (k : ℝ)) := by
    intro i j hij
    rcases Nat.eq_zero_or_pos (i : ℕ) with hi | hi
    · have hiz : (i : ℝ) = 0 := by exact_mod_cast hi
      simp [hiz]
    · have hi1 : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi
      have hjpos : (0 : ℝ) < (j : ℝ) := by
        rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
        · have hjz : (j : ℝ) = 0 := by exact_mod_cast hj
          have hcontra := hij
          simp only [hjz, Real.log_zero] at hcontra
          have : 0 ≤ Real.log (i : ℝ) := Real.log_nonneg (by exact_mod_cast hi)
          linarith
        · exact_mod_cast hj
      have hlt : (i : ℝ) < (j : ℝ) := by
        have hexp := Real.exp_lt_exp.mpr hij
        rwa [Real.exp_log hi1, Real.exp_log hjpos] at hexp
      linarith
  have hcheb := Monovary.sum_mul_sum_le_card_mul_sum hmono
  rw [Fintype.card_fin, sum_log_fin] at hcheb
  have hsumk : (∑ k : Fin N, (k : ℝ)) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
    have h : (∑ k : Fin N, (k : ℝ)) = ((∑ k : Fin N, (k : ℕ) : ℕ) : ℝ) := by
      push_cast
      rfl
    rw [h, sum_fin_val,
      Nat.cast_div (Nat.even_mul_pred_self N).two_dvd (by norm_num),
      Nat.cast_mul, Nat.cast_sub (show 1 ≤ N by omega)]
    norm_num
  rw [hsumk] at hcheb
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hsplit : ((N : ℝ) * ((N : ℝ) - 1) / 2) * Real.log (Nat.factorial (N - 1) : ℝ) =
      (N : ℝ) * (((N : ℝ) - 1) / 2 * Real.log (Nat.factorial (N - 1) : ℝ)) := by ring
  rw [hsplit] at hcheb
  exact le_of_mul_le_mul_left hcheb hNpos

/-- 阶乘对数的二次下界：`∑_{k<N} log k! ≥ (N²/2) log N - 2N²`（`N ≥ 2`）。 -/
theorem sum_log_factorial_lower {N : ℕ} (hN : 2 ≤ N) :
    ((N : ℝ) ^ 2 / 2) * Real.log (N : ℝ) - 2 * (N : ℝ) ^ 2 ≤
      ∑ k : Fin N, Real.log (Nat.factorial k.val : ℝ) := by
  have hN0 : 0 < N := by omega
  have hterm : ∀ k : Fin N,
      (k : ℝ) * Real.log (k : ℝ) - k ≤ Real.log (Nat.factorial k.val : ℝ) := by
    intro k
    rcases Nat.eq_zero_or_pos k.val with h0 | hpos
    · have hk0 : (k : ℝ) = 0 := by exact_mod_cast h0
      have hfac : Nat.factorial k.val = 1 := by rw [h0, Nat.factorial_zero]
      rw [hk0, hfac]
      simp
    · exact log_factorial_ge (by omega)
  have h1 := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hterm k)
  have h2 : (∑ k : Fin N, ((k : ℝ) * Real.log (k : ℝ) - k)) =
      (∑ k : Fin N, (k : ℝ) * Real.log (k : ℝ)) - ∑ k : Fin N, (k : ℝ) := by
    rw [Finset.sum_sub_distrib]
  have hsumk : (∑ k : Fin N, (k : ℝ)) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
    have h : (∑ k : Fin N, (k : ℝ)) = ((∑ k : Fin N, (k : ℕ) : ℕ) : ℝ) := by
      push_cast
      rfl
    rw [h, sum_fin_val,
      Nat.cast_div (Nat.even_mul_pred_self N).two_dvd (by norm_num),
      Nat.cast_mul, Nat.cast_sub (show 1 ≤ N by omega)]
    norm_num
  rw [h2, hsumk] at h1
  have hcheb := sum_mul_log_ge hN0
  -- `log (N-1)` 的下界
  have hlogM : Real.log (N : ℝ) - 1 ≤ Real.log ((N : ℝ) - 1) := by
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hNM : (N : ℝ) / 2 ≤ (N : ℝ) - 1 := by linarith
    have hpos : (0 : ℝ) < (N : ℝ) / 2 := by positivity
    have hle : Real.log ((N : ℝ) / 2) ≤ Real.log ((N : ℝ) - 1) := Real.log_le_log hpos hNM
    have hsplit : Real.log ((N : ℝ) / 2) = Real.log (N : ℝ) - Real.log 2 := by
      rw [Real.log_div (by positivity) two_ne_zero]
    have h2le : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    linarith
  have hMpos : (0 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN0
    linarith
  -- Stirling 下界换到 `N - 1` 的语言
  have hstir : ((N : ℝ) - 1) * Real.log ((N : ℝ) - 1) - ((N : ℝ) - 1) ≤
      Real.log (Nat.factorial (N - 1) : ℝ) := by
    have h := log_factorial_ge (k := N - 1) (by omega)
    have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ N by omega)]
      norm_num
    rwa [hcast] at h
  -- 组合：Chebyshev 下界乘正权重后用 Stirling
  have hstep : ((N : ℝ) - 1) / 2 * (((N : ℝ) - 1) * (Real.log (N : ℝ) - 1) - ((N : ℝ) - 1)) ≤
      ((N : ℝ) - 1) / 2 * Real.log (Nat.factorial (N - 1) : ℝ) := by
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have := mul_le_mul_of_nonneg_left hlogM hMpos
    linarith
  -- 最终二次型比较
  have hfinal : ((N : ℝ) ^ 2 / 2) * Real.log (N : ℝ) - 2 * (N : ℝ) ^ 2 ≤
      ((N : ℝ) - 1) / 2 * (((N : ℝ) - 1) * (Real.log (N : ℝ) - 1) - ((N : ℝ) - 1)) -
        (N : ℝ) * ((N : ℝ) - 1) / 2 := by
    have hSle : Real.log (N : ℝ) ≤ (N : ℝ) / 2 := log_le_half (by exact_mod_cast hN)
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith [hSle, hN2, sq_nonneg ((N : ℝ) - 1)]
  linarith

end SixExponentials
end FormalDerivativeSchanuel
