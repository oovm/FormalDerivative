import FormalDerivativeSchanuel.SixExponentials.SixExpLogUpper
import FormalDerivativeSchanuel.SixExponentials.SixExpStirling

/-!
# 六指数定理：上界的二次型收口

第三十二个逻辑块：把第 3.3 步的对数上界与阶乘和的二次下界合并，得到

\[
\log|\delta|\ \le\ \log N!+NLT_0
+\frac{N^2}{2}\log\frac{2LT_0}{N}+2N^2-\frac N2\log(2LT_0),
\qquad N=D^2 .
\]

负主项 \(\frac{N^2}{2}\log\frac{2LT_0}{N}\) 在 \(N=D^2\)、\(S=O(D^{2/3})\) 下
等于 \(-\frac16D^4\log D+O(D^4)\)，这是第 3.4 步与下界
\(-C_ED^{11/3}\) 相矛盾的量级来源。
-/

open Finset Matrix

namespace FormalDerivativeSchanuel
namespace SixExponentials

/-- 上界的二次型收口。 -/
theorem log_abs_sixDelta_le_quadratic {D S : ℕ} {x : Fin 2 → ℝ} {y : Fin 3 → ℝ}
    {a : Fin (D * D) → ℝ} {nvec : Fin (D * D) → NodeVec S}
    (hx : RatIndep2 x) (hD : 0 < D * D) (hD1 : 1 ≤ D) (hD2 : 2 ≤ D) (hS1 : 1 ≤ S)
    (ha : StrictMono a) (hnode : ∀ k, a k = nodeVal y (nvec k))
    (hL : 0 < freqBound D x) (hT : 0 < nodeBound S y) :
    Real.log |sixDelta x hD a| ≤
      Real.log (Nat.factorial (D * D) : ℝ) +
        (D * D : ℝ) * (freqBound D x * nodeBound S y) +
        ((D * D : ℝ) ^ 2 / 2) * Real.log (2 * freqBound D x * nodeBound S y / (D * D : ℝ)) +
        2 * (D * D : ℝ) ^ 2 -
        ((D * D : ℝ) / 2) * Real.log (2 * freqBound D x * nodeBound S y) := by
  have hN2 : 2 ≤ D * D := by nlinarith
  have hupper := log_abs_sixDelta_le (D := D) (S := S) (x := x) (y := y)
    (a := a) (nvec := nvec) hx hD hD1 hS1 ha hnode hL hT
  have hstir := sum_log_factorial_lower (N := D * D) hN2
  have hcast : ((D * D : ℕ) : ℝ) = (D : ℝ) * (D : ℝ) := by
    push_cast
    ring
  rw [hcast] at hstir
  have hNpos : (0 : ℝ) < (D * D : ℝ) := by exact_mod_cast hD
  have hLpos : (0 : ℝ) < 2 * freqBound D x * nodeBound S y := by positivity
  -- `M = N²/2 - N/2`
  have hM : (((D * D) * (D * D - 1) / 2 : ℕ) : ℝ) =
      (D * D : ℝ) ^ 2 / 2 - (D * D : ℝ) / 2 := by
    rw [Nat.cast_div (Nat.even_mul_pred_self (D * D)).two_dvd (by norm_num : (((2 : ℕ) : ℝ)) ≠ 0),
      Nat.cast_mul, Nat.cast_sub (show 1 ≤ D * D by omega)]
    norm_num
    ring
  -- 对数合并：`M log(2LT) - (N²/2) log N = (N²/2) log(2LT/N) - (N/2) log(2LT)`
  have hlog2 : (((D * D) * (D * D - 1) / 2 : ℕ) : ℝ) *
        Real.log (2 * freqBound D x * nodeBound S y) -
      ((D * D : ℝ) ^ 2 / 2) * Real.log (D * D : ℝ) =
      ((D * D : ℝ) ^ 2 / 2) *
          Real.log (2 * freqBound D x * nodeBound S y / (D * D : ℝ)) -
        ((D * D : ℝ) / 2) * Real.log (2 * freqBound D x * nodeBound S y) := by
    rw [hM,
      Real.log_div hLpos.ne' hNpos.ne']
    ring
  linarith

end SixExponentials
end FormalDerivativeSchanuel
