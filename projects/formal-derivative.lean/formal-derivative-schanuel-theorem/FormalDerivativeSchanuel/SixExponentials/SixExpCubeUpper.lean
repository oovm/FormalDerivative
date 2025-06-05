import FormalDerivativeSchanuel.SixExponentials.SixExpUpperCombined
import FormalDerivativeSchanuel.SixExponentials.SixExpAsymptotic
import FormalDerivativeSchanuel.SixExponentials.SixExpIndex

/-!
# 六指数定理：立方参数下的上界

第三十五个逻辑块：取 \(D=k^3\)、\(S=k^2\)（于是 \(N=D^2=k^6\)、\(S^3=N\)），
把第 3.3 步的二次型上界压成单个参数 `k` 的形式：

\[
\log|\delta|\le C_+(x,y)\,k^{12}-\frac12k^{12}\log k .
\]

其中 \(C_x=|x_1|+|x_2|\)、\(C_y=|y_1|+|y_2|+|y_3|\)，
\(C_+\) 只依赖 `x`、`y`。负主项 \(-\frac12k^{12}\log k\) 与第 3.2 步的
\(O(k^{11})\) 下界构成 3.4 的矛盾。
-/

open Finset Matrix

namespace FormalDerivativeSchanuel
namespace SixExponentials

/-- 频率方向常数 `C_x = |x₁| + |x₂|`。 -/
noncomputable def Cx (x : Fin 2 → ℝ) : ℝ := |x 0| + |x 1|

/-- 节点方向常数 `C_y = |y₁| + |y₂| + |y₃|`。 -/
noncomputable def Cy (y : Fin 3 → ℝ) : ℝ := |y 0| + |y 1| + |y 2|

/-- 上界常数 `C_+`，只依赖 `x`、`y`。 -/
noncomputable def Cplus (x : Fin 2 → ℝ) (y : Fin 3 → ℝ) : ℝ :=
  Cx x * Cy y + 8 + max 0 (Real.log (2 * Cx x * Cy y)) / 2 +
    max 0 (Real.log (2 / (Cx x * Cy y))) / 2

/-- 有理线性独立给出 `C_x > 0`。 -/
theorem Cx_pos {x : Fin 2 → ℝ} (hx : RatIndep2 x) : 0 < Cx x := by
  have h0 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h
    have hx0 : x 0 = 0 := by
      by_contra h0
      exact h (Or.inl h0)
    have hx1 : x 1 = 0 := by
      by_contra h1
      exact h (Or.inr h1)
    have := hx 1 1 (by simp [hx0, hx1])
    norm_num at this
  rw [Cx]
  rcases h0 with h0 | h0
  · have := abs_pos.mpr h0
    have := abs_nonneg (x 1)
    linarith
  · have := abs_pos.mpr h0
    have := abs_nonneg (x 0)
    linarith

/-- 有理线性独立给出 `C_y > 0`。 -/
theorem Cy_pos {y : Fin 3 → ℝ} (hy : RatIndep3 y) : 0 < Cy y := by
  have h0 : y 0 ≠ 0 ∨ y 1 ≠ 0 ∨ y 2 ≠ 0 := by
    by_contra h
    have hy0 : y 0 = 0 := by
      by_contra h0
      exact h (Or.inl h0)
    have hy1 : y 1 = 0 := by
      by_contra h1
      exact h (Or.inr (Or.inl h1))
    have hy2 : y 2 = 0 := by
      by_contra h2
      exact h (Or.inr (Or.inr h2))
    have := hy 1 1 1 (by simp [hy0, hy1, hy2])
    norm_num at this
  rw [Cy]
  rcases h0 with h0 | h0 | h0
  · have := abs_pos.mpr h0
    have := abs_nonneg (y 1)
    have := abs_nonneg (y 2)
    linarith
  · have := abs_pos.mpr h0
    have := abs_nonneg (y 0)
    have := abs_nonneg (y 2)
    linarith
  · have := abs_pos.mpr h0
    have := abs_nonneg (y 0)
    have := abs_nonneg (y 1)
    linarith

set_option maxHeartbeats 1000000 in
/-- 立方参数下的上界。 -/
theorem sixDelta_log_upper_cube {x : Fin 2 → ℝ} {y : Fin 3 → ℝ} {k : ℕ}
    (hx : RatIndep2 x) (hy : RatIndep3 y) (hk : 2 ≤ k)
    {a : Fin ((k ^ 3) * (k ^ 3)) → ℝ}
    {nvec : Fin ((k ^ 3) * (k ^ 3)) → NodeVec (k ^ 2)}
    (ha : StrictMono a) (hnode : ∀ j, a j = nodeVal y (nvec j)) :
    Real.log |sixDelta x (by positivity) a| ≤
      Cplus x y * (k : ℝ) ^ 12 - (1 / 2) * (k : ℝ) ^ 12 * Real.log (k : ℝ) := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by linarith
  have hCx := Cx_pos hx
  have hCy := Cy_pos hy
  have hkpos : 0 < k := by omega
  have hD : 0 < k ^ 3 * k ^ 3 :=
    Nat.mul_pos (pow_pos hkpos 3) (pow_pos hkpos 3)
  have hD1 : 1 ≤ k ^ 3 := by
    have h : 0 < k ^ 3 := pow_pos hkpos 3
    omega
  have hD2 : 2 ≤ k ^ 3 := by
    have h : 2 ^ 3 ≤ k ^ 3 := Nat.pow_le_pow_left hk 3
    norm_num at h ⊢
    omega
  have hS1 : 1 ≤ k ^ 2 := by
    have h : 0 < k ^ 2 := pow_pos hkpos 2
    omega
  have hbox : k ^ 3 * k ^ 3 ≤ (k ^ 2) ^ 3 := by
    rw [← pow_add, ← pow_mul]
  have hLpos : 0 < freqBound (k ^ 3) x := by
    rw [freqBound]
    have h : (1 : ℝ) < ((k ^ 3 : ℕ) : ℝ) := by
      have : (1 : ℕ) < k ^ 3 := by omega
      exact_mod_cast this
    exact mul_pos (by linarith) hCx
  have hTpos : 0 < nodeBound (k ^ 2) y := by
    rw [nodeBound]
    have h : (1 : ℝ) < ((k ^ 2 : ℕ) : ℝ) := by
      have : (1 : ℕ) < k ^ 2 := by nlinarith
      exact_mod_cast this
    exact mul_pos (by linarith) hCy
  have hupper := log_abs_sixDelta_le_quadratic (D := k ^ 3) (S := k ^ 2)
    hx hD hD1 hD2 hS1 ha hnode hLpos hTpos
  -- 统一记号 `K = k`，并把所有自然数转换推进到实数
  push_cast at hupper
  set K : ℝ := (k : ℝ) with hK
  have hK2 : 2 ≤ K := by rw [hK]; exact_mod_cast hk
  have hK0 : 0 < K := by linarith
  have hK1 : 1 ≤ K := by linarith
  have hk3eq : ((k ^ 3 : ℕ) : ℝ) = K ^ 3 := by
    have h1 : ((k ^ 3 : ℕ) : ℝ) = (k : ℝ) ^ 3 := by
      push_cast
      ring
    rw [h1, hK]
  have hk2eq : ((k ^ 2 : ℕ) : ℝ) = K ^ 2 := by
    have h1 : ((k ^ 2 : ℕ) : ℝ) = (k : ℝ) ^ 2 := by
      push_cast
      ring
    rw [h1, hK]
  have hLval : freqBound (k ^ 3) x = (K ^ 3 - 1) * Cx x := by
    rw [freqBound, Cx, hk3eq]
  have hTval : nodeBound (k ^ 2) y = (K ^ 2 - 1) * Cy y := by
    rw [nodeBound, Cy, hk2eq]
  rw [hLval, hTval] at hupper
  -- 逐项估计
  have hT1 : Real.log (Nat.factorial (k ^ 3 * k ^ 3) : ℝ) ≤ K ^ 11 := by
    have h1 := log_factorial_le (N := k ^ 3 * k ^ 3) (by
      have h : 0 < k ^ 3 * k ^ 3 := Nat.mul_pos (pow_pos hkpos 3) (pow_pos hkpos 3)
      omega)
    have hcast : ((k ^ 3 * k ^ 3 : ℕ) : ℝ) = K ^ 6 := by
      have h2 : ((k ^ 3 * k ^ 3 : ℕ) : ℝ) = (k : ℝ) ^ 6 := by
        push_cast
        ring
      rw [h2, hK]
    rw [hcast] at h1
    have hlog : Real.log (K ^ 6) = 6 * Real.log K := by
      rw [Real.log_pow]
      push_cast
      ring
    rw [hlog] at h1
    have hlogk : Real.log K ≤ K := Real.log_le_self (by linarith)
    have hK4 : (6 : ℝ) ≤ K ^ 4 := by nlinarith [hK2]
    have hA : K ^ 6 * (6 * Real.log K) ≤ K ^ 6 * (6 * K) := by
      have h6 : 6 * Real.log K ≤ 6 * K := by linarith
      exact mul_le_mul_of_nonneg_left h6 (by positivity)
    have hB : K ^ 6 * (6 * K) = 6 * K ^ 7 := by ring
    have hC : 6 * K ^ 7 ≤ K ^ 11 := by
      have hml := mul_le_mul_of_nonneg_right hK4 (le_of_lt (pow_pos hK0 7))
      nlinarith [hml]
    linarith
  have hT2 : K ^ 3 * K ^ 3 * ((K ^ 3 - 1) * Cx x * ((K ^ 2 - 1) * Cy y)) ≤
      Cx x * Cy y * K ^ 11 := by
    have h1 : (K ^ 3 - 1) * Cx x ≤ K ^ 3 * Cx x := by
      have : (K ^ 3 - 1 : ℝ) ≤ K ^ 3 := by linarith [pow_pos hK0 3]
      exact mul_le_mul_of_nonneg_right this (le_of_lt hCx)
    have h2 : (K ^ 2 - 1) * Cy y ≤ K ^ 2 * Cy y := by
      have : (K ^ 2 - 1 : ℝ) ≤ K ^ 2 := by linarith [pow_pos hK0 2]
      exact mul_le_mul_of_nonneg_right this (le_of_lt hCy)
    have h3 : (0 : ℝ) ≤ (K ^ 3 - 1) * Cx x := by
      have : (1 : ℝ) ≤ K ^ 3 := by nlinarith [pow_pos hK0 3, hK2]
      nlinarith [hCx, hCx.le, this]
    have h4 : (0 : ℝ) < (K ^ 2 - 1) * Cy y := by
      have : (1 : ℝ) < K ^ 2 := by nlinarith [pow_pos hK0 2, hK2]
      exact mul_pos (by linarith) hCy
    have hstep : K ^ 3 * K ^ 3 * ((K ^ 3 - 1) * Cx x * ((K ^ 2 - 1) * Cy y)) ≤
        K ^ 3 * K ^ 3 * ((K ^ 3 * Cx x) * (K ^ 2 * Cy y)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact mul_le_mul h1 h2 (le_of_lt h4) (by positivity)
    calc K ^ 3 * K ^ 3 * ((K ^ 3 - 1) * Cx x * ((K ^ 2 - 1) * Cy y))
        ≤ K ^ 3 * K ^ 3 * ((K ^ 3 * Cx x) * (K ^ 2 * Cy y)) := hstep
      _ = Cx x * Cy y * K ^ 11 := by ring
  have hT3 : (K ^ 3 * K ^ 3) ^ 2 / 2 *
      Real.log (2 * ((K ^ 3 - 1) * Cx x) * ((K ^ 2 - 1) * Cy y) / (K ^ 3 * K ^ 3)) ≤
      K ^ 12 / 2 * max 0 (Real.log (2 * Cx x * Cy y)) - K ^ 12 / 2 * Real.log K := by
    have hL0 : (0 : ℝ) < (K ^ 3 - 1) * Cx x := by
      have : (1 : ℝ) ≤ K ^ 3 := by nlinarith [pow_pos hK0 3, hK2]
      nlinarith [hCx, this]
    have hT0 : (0 : ℝ) < (K ^ 2 - 1) * Cy y := by
      have : (1 : ℝ) < K ^ 2 := by nlinarith [pow_pos hK0 2, hK2]
      exact mul_pos (by linarith) hCy
    have hNpos : (0 : ℝ) < K ^ 3 * K ^ 3 := by positivity
    have hratio : 2 * ((K ^ 3 - 1) * Cx x) * ((K ^ 2 - 1) * Cy y) / (K ^ 3 * K ^ 3) ≤
        2 * Cx x * Cy y / K := by
      rw [div_le_iff₀ hNpos, div_mul_eq_mul_div, le_div_iff₀ hK0]
      have h1 : (K ^ 3 - 1) ≤ K ^ 3 := by linarith [pow_pos hK0 3]
      have h2 : (K ^ 2 - 1) ≤ K ^ 2 := by linarith [pow_pos hK0 2]
      have hprod : ((K ^ 3 - 1) * Cx x) * ((K ^ 2 - 1) * Cy y) ≤ (K ^ 3 * Cx x) * (K ^ 2 * Cy y) :=
        mul_le_mul (mul_le_mul_of_nonneg_right h1 (le_of_lt hCx))
          (mul_le_mul_of_nonneg_right h2 (le_of_lt hCy)) (le_of_lt hT0) (by positivity)
      nlinarith [hprod, hK0, hCx, hCy]
    have hpos : (0 : ℝ) < 2 * ((K ^ 3 - 1) * Cx x) * ((K ^ 2 - 1) * Cy y) / (K ^ 3 * K ^ 3) := by
      positivity
    have hlog_le : Real.log (2 * ((K ^ 3 - 1) * Cx x) * ((K ^ 2 - 1) * Cy y) / (K ^ 3 * K ^ 3)) ≤
        Real.log (2 * Cx x * Cy y / K) := Real.log_le_log hpos hratio
    have hsplit : Real.log (2 * Cx x * Cy y / K) = Real.log (2 * Cx x * Cy y) - Real.log K :=
      Real.log_div (by positivity) hK0.ne'
    have hcoef : (K ^ 3 * K ^ 3) ^ 2 / 2 = K ^ 12 / 2 := by ring
    have hcoef_pos : (0 : ℝ) ≤ (K ^ 3 * K ^ 3) ^ 2 / 2 := by positivity
    have h1 : Real.log (2 * Cx x * Cy y) ≤ max 0 (Real.log (2 * Cx x * Cy y)) := le_max_right 0 _
    calc (K ^ 3 * K ^ 3) ^ 2 / 2 *
          Real.log (2 * ((K ^ 3 - 1) * Cx x) * ((K ^ 2 - 1) * Cy y) / (K ^ 3 * K ^ 3))
        ≤ (K ^ 3 * K ^ 3) ^ 2 / 2 * Real.log (2 * Cx x * Cy y / K) :=
          mul_le_mul_of_nonneg_left hlog_le hcoef_pos
      _ = (K ^ 3 * K ^ 3) ^ 2 / 2 * (Real.log (2 * Cx x * Cy y) - Real.log K) := by rw [hsplit]
      _ ≤ K ^ 12 / 2 * max 0 (Real.log (2 * Cx x * Cy y)) - K ^ 12 / 2 * Real.log K := by
          rw [hcoef]
          nlinarith [h1, pow_pos hK0 12]
  have hT4 : 2 * (K ^ 3 * K ^ 3) ^ 2 = 2 * K ^ 12 := by ring
  have hT5 : -(K ^ 3 * K ^ 3 / 2) *
      Real.log (2 * ((K ^ 3 - 1) * Cx x) * ((K ^ 2 - 1) * Cy y)) ≤
      K ^ 12 / 2 * max 0 (Real.log (2 / (Cx x * Cy y))) := by
    have hLhalf : K ^ 3 / 2 ≤ (K ^ 3 - 1) := by nlinarith [pow_pos hK0 3, hK2]
    have hThalf : K ^ 2 / 2 ≤ (K ^ 2 - 1) := by nlinarith [pow_pos hK0 2, hK2]
    have hLT : K ^ 5 * Cx x * Cy y / 2 ≤ 2 * ((K ^ 3 - 1) * Cx x) * ((K ^ 2 - 1) * Cy y) := by
      have h1 : K ^ 3 / 2 * Cx x ≤ (K ^ 3 - 1) * Cx x :=
        mul_le_mul_of_nonneg_right hLhalf (le_of_lt hCx)
      have h2 : K ^ 2 / 2 * Cy y ≤ (K ^ 2 - 1) * Cy y :=
        mul_le_mul_of_nonneg_right hThalf (le_of_lt hCy)
      have h3 : (0 : ℝ) ≤ K ^ 3 / 2 * Cx x := by positivity
      have h4 : (0 : ℝ) ≤ K ^ 2 / 2 * Cy y := by positivity
      have h3' : (0 : ℝ) ≤ (K ^ 3 - 1) * Cx x := by
        have hK3 : (1 : ℝ) ≤ K ^ 3 := by nlinarith [pow_pos hK0 3, hK2]
        nlinarith [hCx]
      have := mul_le_mul h1 h2 h4 h3'
      nlinarith [this, hCx, hCy, hK0]
    have hpos : (0 : ℝ) < K ^ 5 * Cx x * Cy y / 2 := by positivity
    have hlog_ge : Real.log (K ^ 5 * Cx x * Cy y / 2) ≤
        Real.log (2 * ((K ^ 3 - 1) * Cx x) * ((K ^ 2 - 1) * Cy y)) :=
      Real.log_le_log hpos hLT
    have hsplit : Real.log (K ^ 5 * Cx x * Cy y / 2) =
        5 * Real.log K + Real.log (Cx x * Cy y / 2) := by
      rw [Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow,
        Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)]
      ring
    have hlogratio : Real.log (2 / (Cx x * Cy y)) = -Real.log (Cx x * Cy y / 2) := by
      have h2 : (2 : ℝ) / (Cx x * Cy y) = (Cx x * Cy y / 2)⁻¹ := by
        field_simp
      rw [h2, Real.log_inv]
    have h5 : Real.log (2 / (Cx x * Cy y)) ≤ max 0 (Real.log (2 / (Cx x * Cy y))) :=
      le_max_right 0 _
    have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK1
    have hle : -(Real.log (2 * ((K ^ 3 - 1) * Cx x) * ((K ^ 2 - 1) * Cy y))) ≤
        max 0 (Real.log (2 / (Cx x * Cy y))) := by
      rw [hlogratio] at h5 ⊢
      nlinarith [hlog_ge, hsplit]
    have hcoef : K ^ 3 * K ^ 3 / 2 ≤ K ^ 12 / 2 := by
      have : K ^ 6 ≤ K ^ 12 := pow_le_pow_right₀ hK1 (by norm_num)
      nlinarith
    have hcoef0 : (0 : ℝ) ≤ K ^ 3 * K ^ 3 / 2 := by positivity
    have h6 : (0 : ℝ) ≤ max 0 (Real.log (2 / (Cx x * Cy y))) := le_max_left 0 _
    calc -(K ^ 3 * K ^ 3 / 2) * Real.log (2 * ((K ^ 3 - 1) * Cx x) * ((K ^ 2 - 1) * Cy y))
        = K ^ 3 * K ^ 3 / 2 * (-(Real.log (2 * ((K ^ 3 - 1) * Cx x) * ((K ^ 2 - 1) * Cy y)))) := by
          ring
      _ ≤ K ^ 3 * K ^ 3 / 2 * max 0 (Real.log (2 / (Cx x * Cy y))) :=
          mul_le_mul_of_nonneg_left hle hcoef0
      _ ≤ K ^ 12 / 2 * max 0 (Real.log (2 / (Cx x * Cy y))) :=
          mul_le_mul_of_nonneg_right hcoef h6
  -- 汇总
  have hk11 : K ^ 11 ≤ K ^ 12 := pow_le_pow_right₀ hK1 (by norm_num)
  have hfin : K ^ 11 + Cx x * Cy y * K ^ 11 + 2 * K ^ 12 ≤
      (Cx x * Cy y + 8 + max 0 (Real.log (2 * Cx x * Cy y)) / 2 +
        max 0 (Real.log (2 / (Cx x * Cy y))) / 2) * K ^ 12 := by
    have h1 : (0 : ℝ) ≤ max 0 (Real.log (2 * Cx x * Cy y)) / 2 := by
      have := le_max_left (0 : ℝ) (Real.log (2 * Cx x * Cy y))
      linarith
    have h2 : (0 : ℝ) ≤ max 0 (Real.log (2 / (Cx x * Cy y))) / 2 := by
      have := le_max_left (0 : ℝ) (Real.log (2 / (Cx x * Cy y)))
      linarith
    have h3 : (0 : ℝ) ≤ Cx x * Cy y := le_of_lt (mul_pos hCx hCy)
    nlinarith [hk11, pow_pos hK0 12, h1, h2, h3]
  rw [Cplus]
  nlinarith [hupper, hT1, hT2, hT3, hT4, hT5, hfin, pow_pos hK0 12, pow_pos hK0 11,
    le_max_left (0 : ℝ) (Real.log (2 * Cx x * Cy y)),
    le_max_right (0 : ℝ) (Real.log (2 * Cx x * Cy y)),
    le_max_left (0 : ℝ) (Real.log (2 / (Cx x * Cy y))),
    le_max_right (0 : ℝ) (Real.log (2 / (Cx x * Cy y))),
    mul_pos hCx hCy]

end SixExponentials
end FormalDerivativeSchanuel
