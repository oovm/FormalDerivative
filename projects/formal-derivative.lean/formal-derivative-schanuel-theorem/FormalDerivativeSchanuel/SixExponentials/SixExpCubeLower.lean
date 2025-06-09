import FormalDerivativeSchanuel.SixExponentials.SixExpLogBound
import FormalDerivativeSchanuel.SixExponentials.SixExpIndex
import FormalDerivativeSchanuel.SixExponentials.SixExpAsymptotic

/-!
# 六指数定理：立方参数下的下界

第三十六个逻辑块：在 \(D=k^3\)、\(S=k^2\) 下把第 3.2 步的范数下界

\[
\log|\delta|\ge -E_0N\log A-(d-1)\bigl(\log N!+E_0N\log(AB)\bigr)
\]

压成单个参数 `k` 的量级 \(O(k^{11})\)。指数上界取
\(E_0=6k^5\)：由 \(m_i\le k^3-1\)、\(n_j\le k^2-1\) 得
\(\sum_{i,j}m_in_j\le 2(k^3-1)\cdot3(k^2-1)\le 6k^5\)。
-/

open Finset Matrix

namespace FormalDerivativeSchanuel
namespace SixExponentials

/-- 下界常数：只依赖数域、清分母因子与共轭上界。 -/
noncomputable def Clower {E : Type*} [Field E] [NumberField E] [Algebra ℚ E]
    (A : ℕ) (Ba : ℝ) : ℝ :=
  6 * Real.log (A : ℝ) +
    ((Module.finrank ℚ E : ℝ) - 1) * (1 + 6 * Real.log ((A : ℝ) * Ba))

/-- 指数向量之和的上界：`∑_{i,j} m_i n_j ≤ 6 k^5`。 -/
theorem sum_exponent_le {k : ℕ} (nvec : Fin (k ^ 3 * k ^ 3) → NodeVec (k ^ 2))
    (m n : Fin (k ^ 3 * k ^ 3)) :
    ∑ i : Fin 2, ∑ j : Fin 3, mfOf (k ^ 3) m i * nfOf nvec n j ≤ 6 * k ^ 5 := by
  have hm1 : ∀ i : Fin 2, mfOf (k ^ 3) m i ≤ k ^ 3 - 1 := by
    intro i
    fin_cases i
    · simp only [mfOf, Matrix.cons_val_zero]
      exact Nat.le_sub_one_of_lt (Fin.isLt _)
    · simp only [mfOf, Matrix.cons_val_one, Matrix.head_cons]
      exact Nat.le_sub_one_of_lt (Fin.isLt _)
  have hn1 : ∀ j : Fin 3, nfOf nvec n j ≤ k ^ 2 - 1 := by
    intro j
    exact Nat.le_sub_one_of_lt (nvec n j).isLt
  have h1 : (∑ i : Fin 2, mfOf (k ^ 3) m i) ≤ 2 * (k ^ 3 - 1) := by
    calc ∑ i : Fin 2, mfOf (k ^ 3) m i ≤ ∑ _i : Fin 2, (k ^ 3 - 1) :=
          Finset.sum_le_sum (fun i _ => hm1 i)
      _ = 2 * (k ^ 3 - 1) := by simp [Finset.sum_const, nsmul_eq_mul]
  have h2 : (∑ j : Fin 3, nfOf nvec n j) ≤ 3 * (k ^ 2 - 1) := by
    calc ∑ j : Fin 3, nfOf nvec n j ≤ ∑ _j : Fin 3, (k ^ 2 - 1) :=
          Finset.sum_le_sum (fun j _ => hn1 j)
      _ = 3 * (k ^ 2 - 1) := by simp [Finset.sum_const, nsmul_eq_mul]
  calc ∑ i : Fin 2, ∑ j : Fin 3, mfOf (k ^ 3) m i * nfOf nvec n j
      = (∑ i : Fin 2, mfOf (k ^ 3) m i) * (∑ j : Fin 3, nfOf nvec n j) := by
        rw [Finset.sum_mul_sum]
    _ ≤ (2 * (k ^ 3 - 1)) * (3 * (k ^ 2 - 1)) := Nat.mul_le_mul h1 h2
    _ ≤ (2 * k ^ 3) * (3 * k ^ 2) := by
        refine Nat.mul_le_mul ?_ ?_
        · exact Nat.mul_le_mul_left 2 (Nat.sub_le _ _)
        · exact Nat.mul_le_mul_left 3 (Nat.sub_le _ _)
    _ = 6 * k ^ 5 := by ring

set_option maxHeartbeats 1000000 in
/-- 立方参数下的下界。 -/
theorem sixDelta_log_lower_cube
    {E : Type*} [Field E] [NumberField E] [Algebra ℚ E]
    (ι : E →ₐ[ℚ] ℂ) (A : ℕ) {β : Fin 2 → Fin 3 → E} {Ba : ℝ}
    {x : Fin 2 → ℝ} {y : Fin 3 → ℝ}
    (hβ : ∀ i j, ι (β i j) = (A : ℂ) * ((Real.exp (x i * y j) : ℝ) : ℂ))
    (hb : ∀ i j, IsIntegral ℤ (β i j)) (hA : 1 ≤ A) (hBa : 1 ≤ Ba)
    (hβnorm : ∀ σ : E →ₐ[ℚ] ℂ, σ ≠ ι → ∀ i j, ‖σ (β i j)‖ ≤ (A : ℝ) * Ba)
    (hx : RatIndep2 x) (hy : RatIndep3 y) {k : ℕ} (hk : 2 ≤ k)
    {a : Fin ((k ^ 3) * (k ^ 3)) → ℝ}
    {nvec : Fin ((k ^ 3) * (k ^ 3)) → NodeVec (k ^ 2)}
    (ha : StrictMono a) (hnode : ∀ j, a j = nodeVal y (nvec j)) :
    -(Clower (E := E) A Ba * (k : ℝ) ^ 11) ≤ Real.log |sixDelta x (by positivity) a| := by
  have hkpos : 0 < k := by omega
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hK : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by linarith
  have hD : 0 < k ^ 3 * k ^ 3 := Nat.mul_pos (pow_pos hkpos 3) (pow_pos hkpos 3)
  have hle : ∀ m n, ∑ i : Fin 2, ∑ j : Fin 3,
      mfOf (k ^ 3) m i * nfOf nvec n j ≤ 6 * k ^ 5 :=
    fun m n => sum_exponent_le nvec m n
  have hlower := log_abs_det_lower_bound (E := E) ι A (E0 := 6 * k ^ 5) hβ hb
    (mfOf (k ^ 3)) (nfOf nvec) hle hA hBa hβnorm
    (injective_freqOf_mfOf hx) (strictMono_nodeOf_nfOf hD ha hnode)
    (det_expFinMat_ne_zero hx hD ha hnode)
  rw [← sixDelta_eq_det_expFinMat hD hnode] at hlower
  push_cast at hlower
  -- 阶乘对数上界
  have hNfac : Real.log (Nat.factorial (k ^ 3 * k ^ 3) : ℝ) ≤ (k : ℝ) ^ 11 := by
    have h1 := log_factorial_le (N := k ^ 3 * k ^ 3) (by
      have h : 0 < k ^ 3 * k ^ 3 := Nat.mul_pos (pow_pos hkpos 3) (pow_pos hkpos 3)
      omega)
    have hcast : ((k ^ 3 * k ^ 3 : ℕ) : ℝ) = (k : ℝ) ^ 6 := by
      push_cast
      ring
    rw [hcast] at h1
    have hlog : Real.log ((k : ℝ) ^ 6) = 6 * Real.log (k : ℝ) := by
      rw [Real.log_pow]
      push_cast
      ring
    rw [hlog] at h1
    have hlogk : Real.log (k : ℝ) ≤ (k : ℝ) := Real.log_le_self (by linarith)
    have hK4 : (6 : ℝ) ≤ (k : ℝ) ^ 4 := by
      have h : (2 : ℝ) ^ 4 ≤ (k : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hk2 4
      norm_num at h ⊢
      linarith
    have hA' : (k : ℝ) ^ 6 * (6 * Real.log (k : ℝ)) ≤ (k : ℝ) ^ 6 * (6 * (k : ℝ)) := by
      have h6 : 6 * Real.log (k : ℝ) ≤ 6 * (k : ℝ) := by linarith
      exact mul_le_mul_of_nonneg_left h6 (by positivity)
    have hC : 6 * (k : ℝ) ^ 7 ≤ (k : ℝ) ^ 11 := by
      have hml := mul_le_mul_of_nonneg_right hK4 (le_of_lt (pow_pos hK 7))
      nlinarith [hml]
    have hB : (k : ℝ) ^ 6 * (6 * (k : ℝ)) = 6 * (k : ℝ) ^ 7 := by ring
    linarith [h1, hA', hB, hC]
  have hlogA : 0 ≤ Real.log (A : ℝ) := Real.log_nonneg (by exact_mod_cast hA)
  have hlogAB : 0 ≤ Real.log ((A : ℝ) * Ba) := by
    apply Real.log_nonneg
    have h1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
    nlinarith
  have hfr : 1 ≤ Module.finrank ℚ E := Module.finrank_pos
  have hcast_fr : ((Module.finrank ℚ E - 1 : ℕ) : ℝ) = (Module.finrank ℚ E : ℝ) - 1 := by
    rw [Nat.cast_sub hfr]
    norm_num
  rw [hcast_fr] at hlower
  have hE0N : 6 * (k : ℝ) ^ 5 * ((k : ℝ) ^ 3 * (k : ℝ) ^ 3) = 6 * (k : ℝ) ^ 11 := by ring
  -- 合并估计
  have hfinal : 6 * (k : ℝ) ^ 5 * ((k : ℝ) ^ 3 * (k : ℝ) ^ 3) * Real.log (A : ℝ) +
      ((Module.finrank ℚ E : ℝ) - 1) *
        (Real.log (Nat.factorial (k ^ 3 * k ^ 3) : ℝ) +
          6 * (k : ℝ) ^ 5 * ((k : ℝ) ^ 3 * (k : ℝ) ^ 3) * Real.log ((A : ℝ) * Ba)) ≤
      Clower (E := E) A Ba * (k : ℝ) ^ 11 := by
    rw [hE0N, Clower]
    have hd1 : (0 : ℝ) ≤ (Module.finrank ℚ E : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (Module.finrank ℚ E : ℝ) := by exact_mod_cast hfr
      linarith
    have hK11 : (0 : ℝ) < (k : ℝ) ^ 11 := pow_pos hK 11
    nlinarith [hNfac, hlogA, hlogAB, hd1, hK11]
  linarith [hlower, hfinal]

end SixExponentials
end FormalDerivativeSchanuel
