import FormalDerivativeSchanuel.SixExponentials.SixExpDelta
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# 六指数定理：同一行列式对数形式的上界

第三十个逻辑块：把第 3.3 步的乘积形式上界取对数，得到与第 3.2 步对数下界同型的
不等式

\[
\log|\delta|\le \log N!+N\,L\,T_0+M\log(2LT_0)-\sum_{k<N}\log k!,
\qquad M=\frac{N(N-1)}2,
\]

其中 `N = D * D`、`L = freqBound D x`、`T₀ = nodeBound S y`。

这一步只做取对数与乘积展开，不含 Stirling 估计；阶乘和的下界是下一个逻辑块。
-/

open Finset Matrix

namespace FormalDerivativeSchanuel
namespace SixExponentials

/-- 乘积块 `L^k e^{LT} / k!` 的对数展开。 -/
theorem log_prod_factor {N : ℕ} {L T : ℝ} (hL : 0 < L) :
    Real.log (∏ k : Fin N,
        (L ^ k.val * Real.exp (L * T) / (Nat.factorial k.val : ℝ))) =
      (∑ k : Fin N, (k.val : ℝ)) * Real.log L + (N : ℝ) * (L * T) -
        ∑ k : Fin N, Real.log (Nat.factorial k.val : ℝ) := by
  have hfac : ∀ k : Fin N, (0 : ℝ) < (Nat.factorial k.val : ℝ) := fun k => by
    exact_mod_cast Nat.factorial_pos k.val
  have hterm : ∀ k : Fin N,
      Real.log (L ^ k.val * Real.exp (L * T) / (Nat.factorial k.val : ℝ)) =
        (k.val : ℝ) * Real.log L + L * T - Real.log (Nat.factorial k.val : ℝ) := by
    intro k
    rw [Real.log_div (mul_ne_zero (pow_ne_zero _ hL.ne') (Real.exp_pos _).ne')
      (hfac k).ne', Real.log_mul (pow_ne_zero _ hL.ne') (Real.exp_pos _).ne',
      Real.log_pow, Real.log_exp]
  rw [Real.log_prod (fun k _ => (div_pos (mul_pos (pow_pos hL _) (Real.exp_pos _))
    (hfac k)).ne')]
  rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

/-- 同一行列式的对数形式上界。 -/
theorem log_abs_sixDelta_le {D S : ℕ} {x : Fin 2 → ℝ} {y : Fin 3 → ℝ}
    {a : Fin (D * D) → ℝ} {nvec : Fin (D * D) → NodeVec S}
    (hx : RatIndep2 x) (hD : 0 < D * D) (hD1 : 1 ≤ D) (hS1 : 1 ≤ S)
    (ha : StrictMono a) (hnode : ∀ k, a k = nodeVal y (nvec k))
    (hL : 0 < freqBound D x) (hT : 0 < nodeBound S y) :
    Real.log |sixDelta x hD a| ≤
      Real.log (Nat.factorial (D * D) : ℝ) +
        (D * D : ℝ) * (freqBound D x * nodeBound S y) +
        (((D * D) * (D * D - 1) / 2 : ℕ) : ℝ) *
          Real.log (2 * freqBound D x * nodeBound S y) -
        ∑ k : Fin (D * D), Real.log (Nat.factorial k.val : ℝ) := by
  have hδne : sixDelta x hD a ≠ 0 := sixDelta_ne_zero hx hD ha
  have hmain := sixDelta_abs_le (D := D) (S := S) (x := x) (y := y)
    (a := a) (nvec := nvec) hD hD1 hS1 ha hnode
  have hfac : ∀ k : Fin (D * D), (0 : ℝ) < (Nat.factorial k.val : ℝ) := fun k => by
    exact_mod_cast Nat.factorial_pos k.val
  have hprodpos : (0 : ℝ) < ∏ k : Fin (D * D),
      (freqBound D x ^ k.val * Real.exp (freqBound D x * nodeBound S y) /
        (Nat.factorial k.val : ℝ)) :=
    Finset.prod_pos fun k _ =>
      div_pos (mul_pos (pow_pos hL _) (Real.exp_pos _)) (hfac k)
  have hNpos : (0 : ℝ) < (Nat.factorial (D * D) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (D * D)
  have h2T : (0 : ℝ) < 2 * nodeBound S y := by linarith
  have hlog := Real.log_le_log (abs_pos.mpr hδne) hmain
  rw [Real.log_mul (mul_ne_zero hNpos.ne' hprodpos.ne') (pow_ne_zero _ h2T.ne'),
    Real.log_mul hNpos.ne' hprodpos.ne',
    log_prod_factor (N := D * D) (T := nodeBound S y) hL, Real.log_pow] at hlog
  have hsum : (∑ k : Fin (D * D), (k.val : ℝ)) =
      (((D * D) * (D * D - 1) / 2 : ℕ) : ℝ) := by
    have h := sum_fin_val (D * D)
    rw [← h]
    push_cast
    rfl
  have hcast : ((D * D : ℕ) : ℝ) = (D : ℝ) * (D : ℝ) := by
    push_cast
    ring
  have harg : Real.log (freqBound D x) + Real.log (2 * nodeBound S y) =
      Real.log (2 * freqBound D x * nodeBound S y) := by
    rw [← Real.log_mul hL.ne' h2T.ne']
    congr 1
    ring
  have hM : (((D * D) * (D * D - 1) / 2 : ℕ) : ℝ) * Real.log (freqBound D x) +
      (((D * D) * (D * D - 1) / 2 : ℕ) : ℝ) * Real.log (2 * nodeBound S y) =
      (((D * D) * (D * D - 1) / 2 : ℕ) : ℝ) *
        Real.log (2 * freqBound D x * nodeBound S y) := by
    rw [← mul_add, harg]
  rw [hsum, hcast] at hlog
  linarith

end SixExponentials
end FormalDerivativeSchanuel
