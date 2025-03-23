import FormalDerivativeRiemann.StepanovCount
import FormalDerivativeRiemann.StepanovGeneral

set_option maxHeartbeats 2000000
set_option autoImplicit false

/-!
# Stepanov 根数界：参数选取与特征和平方根界

对 `q = #F ≥ 100`、`q = 2h + 1`，取参数

`m = Nat.sqrt q`、`N = m / 2 + 2`、`b = h - 2`。

本文件验证线性系统的全部数值条件，把 `StepanovCount.root_count_bound_of_solution`
变成实际根数界

`#roots(f^h - 1) ≤ q/2 + 9√q`，

并用非平方数 `λ`（`(λ f)^h = -f^h`）把同一结论搬到 `f^h + 1`。最终得到
任意三次 `f` 的特征和平方根界

`|Σ_x η(f(x))| ≤ 20√q`（当 `√q ≤ ringChar F`，例如素域）。

注意：本路线给出的常数为 `20`，不是 Weil 界 `2`；后者需要更深的输入。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-! ## 辅助：`-p` 的根数 -/

/-- 取负不改变根数。 -/
theorem rootCount_neg (p : F[X]) : rootCount F (-p) = rootCount F p := by
  unfold rootCount
  congr 1
  apply Finset.filter_congr
  intro x _
  simp

/-! ## 单个三次多项式的根数界 -/

/-- **Stepanov 根数界**：`q ≥ 100`、`√q ≤ ringChar F` 时，
`#roots(f^h - 1) ≤ q/2 + 9√q`（`f` 非零三次）。 -/
theorem rootCount_le_sqrt {f : F[X]} (hf : f ≠ 0) (hfdeg : f.natDegree = 3)
    (hF : ringChar F ≠ 2) (hmring : Nat.sqrt (Fintype.card F) ≤ ringChar F)
    (hq100 : 100 ≤ Fintype.card F) :
    (rootCount F (f ^ (Fintype.card F / 2) - 1) : ℝ)
      ≤ (Fintype.card F : ℝ) / 2 + 9 * Real.sqrt (Fintype.card F : ℝ) := by
  set q := Fintype.card F with hqdef
  set h := q / 2 with hhdef
  set m := Nat.sqrt q with hmdef
  set N := m / 2 + 2 with hNdef
  set b := h - 2 with hbdef
  have hq2 : q = 2 * h + 1 := by
    have h' := two_mul_card_div_two (F := F) hF
    rw [← hqdef, ← hhdef] at h'
    omega
  have hq1 : 1 < q := by omega
  have hh2 : 2 ≤ h := by omega
  have hb1 : 1 ≤ b := by omega
  have hb : b ≤ h - 2 := by omega
  -- sqrt 事实
  have hm_sq : m ^ 2 ≤ q := Nat.sqrt_le' q
  have hm_lt : q < (m + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt' q
    simpa [Nat.succ_eq_add_one] using this
  have hm_ge : 10 ≤ m := by
    have h100 : 100 ≤ q := hq100
    have hsq : Nat.sqrt 100 ≤ Nat.sqrt q := Nat.sqrt_le_sqrt h100
    have h10 : Nat.sqrt 100 = 10 := by norm_num
    rw [h10] at hsq
    simpa [hmdef] using hsq
  -- `2m ≤ h`（由 `(2m)^2 ≤ h^2`）
  have h2m_le : 2 * m ≤ h := by
    have h1 : (2 * m) * (2 * m) ≤ h * h := by
      have : (2 * m) * (2 * m) = 4 * m ^ 2 := by ring
      have : h * h = h ^ 2 := by ring
      nlinarith [hm_sq, hq2, hq100]
    exact Nat.mul_self_le_mul_self_iff.mp h1
  -- `5m ≤ 2h + 1`
  have h5m : 5 * m ≤ 2 * h + 1 := by
    have h1 : (5 * m) * (5 * m) ≤ (2 * h + 1) * (2 * h + 1) := by
      have h1' : (5 * m) * (5 * m) = 25 * m ^ 2 := by ring
      have h2' : (2 * h + 1) * (2 * h + 1) = 4 * h ^ 2 + 4 * h + 1 := by ring
      nlinarith [hm_sq, hq2, hq100]
    exact Nat.mul_self_le_mul_self_iff.mp h1
  -- 条件
  have hbq : b + 2 * m + 2 < q := by
    have h1 : b + 2 * m + 2 = h + 2 * m := by omega
    rw [h1]
    omega
  have hNb : N + b + 2 * m < q := by
    have h2N : 2 * (N + b + 2 * m) = 2 * h + 2 * (m / 2 + 2 * m) := by omega
    have h2m : 2 * (m / 2 + 2 * m) ≤ 5 * m := by omega
    omega
  -- 维数不等式：奇数求和恒等式 `Σ (2j+1) = m²`
  have hodd : ∑ j : Fin m, (2 * (j : ℕ) + 1) = m ^ 2 := by
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih]
        ring
  have hsum_eq : ∑ j : Fin m, (N + b + 2 * (j : ℕ) + 1) = m * (N + b) + m ^ 2 := by
    calc ∑ j : Fin m, (N + b + 2 * (j : ℕ) + 1)
        = ∑ j : Fin m, ((N + b) + (2 * (j : ℕ) + 1)) := by
          apply Finset.sum_congr rfl
          intro j _
          ring
      _ = ∑ _j : Fin m, (N + b) + ∑ j : Fin m, (2 * (j : ℕ) + 1) :=
          Finset.sum_add_distrib
      _ = m * (N + b) + m ^ 2 := by
          rw [hodd]
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hDimprod : m * (N + b) + m ^ 2 < 2 * ((N + 1) * (b + 1)) := by
    have hA1 : m ≤ 2 * (m / 2) + 1 := by omega
    have hA2 : 2 * (m / 2) ≤ m := by omega
    have h1 : N + b = m / 2 + (b + 1) + 1 := by omega
    have h2 : N + 1 = m / 2 + 3 := by omega
    have hm2' : m ^ 2 ≤ 2 * ((b + 1) + 1) + 1 := by omega
    have hb_ge : 40 ≤ b + 1 := by omega
    rw [h1, h2]
    nlinarith [hA1, hA2, hm2', hq100, hm_ge, hb_ge]
  have hDim : ∑ j : Fin m, (N + b + 2 * (j : ℕ) + 1) < 2 * ((N + 1) * (b + 1)) := by
    rw [hsum_eq]
    exact hDimprod
  -- 首一性
  have hM : (X ^ q - X : F[X]).Monic :=
    Polynomial.monic_X_pow_sub (p := (X : F[X])) (by
      rw [Polynomial.degree_X]
      exact_mod_cast hq1)
  -- 应用根数界
  have hmain := root_count_bound_of_solution (F := F) (N := N) (b := b) (m := m) (h := h)
    hq2 hh2 hmring hb1 hb hbq hq1 hNb hf hfdeg hM hDim
  -- 转到实数
  have hmR : (m : ℝ) * (rootCount F (f ^ h - 1) : ℝ)
      ≤ (3 * m + (3 * h + (q * N + b)) : ℕ) := by
    exact_mod_cast hmain
  have hm0 : (0 : ℝ) < m := by
    have : 0 < m := by omega
    exact_mod_cast this
  have hB : ((3 * m + (3 * h + (q * N + b)) : ℕ) : ℝ)
      ≤ 3 * m + (q : ℝ) * m / 2 + 4 * q := by
    have hN' : (N : ℝ) ≤ (m : ℝ) / 2 + 2 := by
      have hNm : N = m / 2 + 2 := rfl
      rw [hNm]
      push_cast
      have hcast : ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) / 2 := Nat.cast_div_le
      linarith
    have hb' : (b : ℝ) ≤ (h : ℝ) := by
      have : b ≤ h := by omega
      exact_mod_cast this
    have hh' : (h : ℝ) ≤ (q : ℝ) / 2 := by
      have h1 : 2 * h = q - 1 := by omega
      have h2 : (2 * h : ℝ) = ((q - 1 : ℕ) : ℝ) := by exact_mod_cast h1
      have h3 : ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ) := by
        have h4 : q - 1 ≤ q := by omega
        exact_mod_cast h4
      linarith
    have hqN : (q : ℝ) * (N : ℝ) ≤ (q : ℝ) * ((m : ℝ) / 2 + 2) := by
      apply mul_le_mul_of_nonneg_left hN'
      positivity
    push_cast
    nlinarith
  have hdiv : (rootCount F (f ^ h - 1) : ℝ) ≤
      (3 * m + (q : ℝ) * m / 2 + 4 * q) / m := by
    have h1 : (rootCount F (f ^ h - 1) : ℝ) ≤
        ((3 * m + (3 * h + (q * N + b)) : ℕ) : ℝ) / m := by
      rw [le_div_iff₀ hm0]
      rw [mul_comm (rootCount F (f ^ h - 1) : ℝ) (m : ℝ)]
      exact hmR
    have h2 : ((3 * m + (3 * h + (q * N + b)) : ℕ) : ℝ) / m
        ≤ (3 * m + (q : ℝ) * m / 2 + 4 * q) / m := by
      apply div_le_div_of_nonneg_right hB (le_of_lt hm0)
    linarith
  have hfinal : (3 * m + (q : ℝ) * m / 2 + 4 * q) / m
      ≤ (q : ℝ) / 2 + 9 * Real.sqrt (q : ℝ) := by
    rw [div_le_iff₀ hm0]
    have hsqrt_sq : (Real.sqrt (q : ℝ)) ^ 2 = (q : ℝ) :=
      Real.sq_sqrt (by positivity)
    have hsqrt10 : 10 ≤ Real.sqrt (q : ℝ) := by
      have h1 : Real.sqrt (100 : ℝ) ≤ Real.sqrt (q : ℝ) := by
        apply Real.sqrt_le_sqrt
        exact_mod_cast hq100
      have h2 : Real.sqrt (100 : ℝ) = 10 := by
        rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    have hsqrt_le : Real.sqrt (q : ℝ) ≤ 2 * m := by
      have h1 : Real.sqrt (q : ℝ) < (m : ℝ) + 1 := by
        rw [Real.sqrt_lt' (by positivity)]
        have h2 : (q : ℝ) < ((m : ℝ) + 1) ^ 2 := by
          have := hm_lt
          push_cast
          exact_mod_cast this
        simpa [add_comm] using h2
      have hm1 : (1 : ℝ) ≤ m := by
        have : 1 ≤ m := by omega
        exact_mod_cast this
      linarith
    have hm_le_sqrt : (m : ℝ) ≤ Real.sqrt (q : ℝ) := by
      have h1 : (m : ℝ) ^ 2 ≤ (q : ℝ) := by
        have := hm_sq
        exact_mod_cast this
      have h2 : (0 : ℝ) ≤ m := le_of_lt hm0
      calc (m : ℝ) = Real.sqrt ((m : ℝ) ^ 2) := (Real.sqrt_sq h2).symm
        _ ≤ Real.sqrt (q : ℝ) := Real.sqrt_le_sqrt h1
    nlinarith [hsqrt_sq, hsqrt_le, hm_le_sqrt, hsqrt10, Real.sqrt_nonneg (q : ℝ), hm0]
  calc (rootCount F (f ^ h - 1) : ℝ)
      ≤ (3 * m + (q : ℝ) * m / 2 + 4 * q) / m := hdiv
    _ ≤ (q : ℝ) / 2 + 9 * Real.sqrt (q : ℝ) := hfinal

/-! ## 特征和的平凡界与 `f^h + 1` -/

/-- 特征和的平凡界：`|Σ η(f(x))| ≤ q`。 -/
theorem abs_sum_quadraticChar_le_card (f : F[X]) :
    |((∑ x : F, quadraticChar F (f.eval x) : ℤ) : ℝ)| ≤ (Fintype.card F : ℝ) := by
  have hterm : ∀ x : F, |((quadraticChar F (f.eval x) : ℤ) : ℝ)| ≤ 1 := by
    intro x
    by_cases hx : f.eval x = 0
    · rw [hx, quadraticChar_zero]
      norm_num
    · rcases quadraticChar_dichotomy hx with h | h <;> rw [h] <;> norm_num
  have hcast : ((∑ x : F, quadraticChar F (f.eval x) : ℤ) : ℝ)
      = ∑ x : F, ((quadraticChar F (f.eval x) : ℤ) : ℝ) := by
    push_cast
    rfl
  rw [hcast]
  calc |∑ x : F, ((quadraticChar F (f.eval x) : ℤ) : ℝ)|
      ≤ ∑ x : F, |((quadraticChar F (f.eval x) : ℤ) : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x : F, (1 : ℝ) := Finset.sum_le_sum (fun x _ => hterm x)
    _ = (Fintype.card F : ℝ) := by simp

/-- 非平方数 `λ` 把 `f^h + 1` 变成 `(λ f)^h - 1`，从而同一根数界适用。 -/
theorem rootCount_plus_one_le {f : F[X]} (hf : f ≠ 0) (hfdeg : f.natDegree = 3)
    (hF : ringChar F ≠ 2) (hmring : Nat.sqrt (Fintype.card F) ≤ ringChar F)
    (hq100 : 100 ≤ Fintype.card F) :
    (rootCount F (f ^ (Fintype.card F / 2) + 1) : ℝ)
      ≤ (Fintype.card F : ℝ) / 2 + 9 * Real.sqrt (Fintype.card F : ℝ) := by
  obtain ⟨lam, hlam⟩ := FiniteField.exists_nonsquare (F := F) hF
  have hlam0 : lam ≠ 0 := by
    intro h0
    apply hlam
    rw [h0]
    exact ⟨0, by norm_num⟩
  have hchar : quadraticChar F lam = -1 :=
    (quadraticChar_neg_one_iff_not_isSquare (F := F) (a := lam)).mpr hlam
  have hpow : lam ^ (Fintype.card F / 2) = -1 := by
    rcases FiniteField.pow_dichotomy (F := F) hF hlam0 with h | h
    · exfalso
      rw [quadraticChar_eq_pow_of_char_ne_two (F := F) hF hlam0, h, if_pos rfl] at hchar
      norm_num at hchar
    · exact h
  have hcubic : (Polynomial.C lam * f).natDegree = 3 := by
    rw [Polynomial.natDegree_C_mul hlam0, hfdeg]
  have hroot : rootCount F ((Polynomial.C lam * f) ^ (Fintype.card F / 2) - 1)
      = rootCount F (f ^ (Fintype.card F / 2) + 1) := by
    have hCpow : (Polynomial.C lam) ^ (Fintype.card F / 2) = (-1 : F[X]) := by
      rw [← Polynomial.C_pow, hpow]
      simp
    have hp : (Polynomial.C lam * f) ^ (Fintype.card F / 2) - 1
        = -(f ^ (Fintype.card F / 2) + 1) := by
      rw [mul_pow, hCpow]
      ring
    rw [hp, rootCount_neg]
  rw [← hroot]
  exact rootCount_le_sqrt (F := F)
    (mul_ne_zero (Polynomial.C_ne_zero.mpr hlam0) hf) hcubic hF hmring hq100

/-- **Stepanov 特征和平方根界**：任意非零三次 `f`，当 `√q ≤ ringChar F` 时
`|Σ_x η(f(x))| ≤ 20√q`。 -/
theorem stepanov_character_sum_bound {f : F[X]} (hf : f ≠ 0)
    (hfdeg : f.natDegree = 3) (hF : ringChar F ≠ 2)
    (hmring : Nat.sqrt (Fintype.card F) ≤ ringChar F) :
    |((∑ x : F, quadraticChar F (f.eval x) : ℤ) : ℝ)|
      ≤ 20 * Real.sqrt (Fintype.card F : ℝ) := by
  set q := Fintype.card F with hqdef
  by_cases hq : q < 100
  · -- 平凡界
    have h1 := abs_sum_quadraticChar_le_card (F := F) f
    have hqle : (q : ℝ) ≤ 20 * Real.sqrt (q : ℝ) := by
      have hsqrt_lt : Real.sqrt (q : ℝ) < 10 := by
        rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 10)]
        exact_mod_cast hq
      have hsq : (Real.sqrt (q : ℝ)) ^ 2 = (q : ℝ) := Real.sq_sqrt (by positivity)
      nlinarith [Real.sqrt_nonneg (q : ℝ), hsqrt_lt, hsq]
    linarith
  · -- Stepanov 界
    push_neg at hq
    have hsep₀ := rootCount_le_sqrt (F := F) hf hfdeg hF hmring hq
    have hnonsep₀ := rootCount_plus_one_le (F := F) hf hfdeg hF hmring hq
    have hrf := rootCount_cubic_le (F := F) f hf hfdeg
    have hrf' : (rootCount F f : ℝ) ≤ 3 := by exact_mod_cast hrf
    have hsqrt15 : (1.5 : ℝ) ≤ Real.sqrt (q : ℝ) := by
      have h1 : Real.sqrt (9 : ℝ) ≤ Real.sqrt (q : ℝ) := by
        apply Real.sqrt_le_sqrt
        exact_mod_cast (by omega : 9 ≤ q)
      have h2 : Real.sqrt (9 : ℝ) = 3 := by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    have hmain := abs_sum_quadraticChar_le_of_rootCount (F := F) hF f (C := 10)
      (by linarith [hsep₀, hrf', hsqrt15])
      (by linarith [hnonsep₀, hrf', hsqrt15])
    calc |((∑ x : F, quadraticChar F (f.eval x) : ℤ) : ℝ)|
        ≤ 2 * 10 * Real.sqrt (q : ℝ) := hmain
      _ = 20 * Real.sqrt (q : ℝ) := by ring

end FormalDerivativeRiemann
