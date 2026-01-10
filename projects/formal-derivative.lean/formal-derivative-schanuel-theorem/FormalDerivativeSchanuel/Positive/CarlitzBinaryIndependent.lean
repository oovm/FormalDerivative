import FormalDerivativeSchanuel.Positive.CarlitzBinaryInstance
import FormalDerivativeSchanuel.Positive.ThetaTranscendental

/-!
# 二元实例：两个对数点的 `F₂[θ]`-线性无关（25 号 · 第 3 步·二元实例，q = 2）

接 `CarlitzBinaryInstance`（`λ₁ = log_C(u)`、`λ₂ = log_C(u/(1+u))`，指数值
`e_C(λ₁) = u`、`e_C(λ₂) = u/(1+u)`），本块证明

`A(θ)·λ₁ + B(θ)·λ₂ = 0 ⇒ A = B = 0`（`A, B ∈ F₂[θ]`）。

证明策略（顶项/pole 比较）：

1. 令 `w = 1/(θ+1) = u/(1+u)`，归纳证明 `(θ+1)^{2^n}·C_{θ^n}(w)` 的
   `u`-支撑不超过 `0`；
2. 对 `e = deg B` 推出 `(θ+1)^{2^e}·C_B(w)` 的支撑不超过 `0`；
3. 对线性关系施用 `e_C`（`F₂`-线性 + 交织 `e_C(A(θ)z) = C_A(e_C z)`）得
   `C_A(u) + C_B(w) = 0`；
4. 同乘 `θ^{2^d}(θ+1)^{2^e}`（`d = deg A`）：第一项在 `u^0` 的系数为 `1`，
   第二项的支撑 `≤ −2^d < 0`，故和的 `u^0` 系数为 `1`，与 `0` 矛盾。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace Omega

open Polynomial HahnSeries

/-! ## `w = 1/(θ+1)` 与 `θ+1` -/

/-- `w = 1/(θ+1) = u/(1+u)`：第二个对数点的指数值。 -/
noncomputable def wInf : KInf := (thetaInf + 1)⁻¹

/-- `θ+1 ≠ 0`。 -/
theorem one_add_thetaInf_ne_zero : (thetaInf + 1 : KInf) ≠ 0 := by
  intro h
  have hT : HasTopTerm (thetaInf + 1) 0 := by
    have := hasTopTerm_one.add hasSupportLe_thetaInf (by norm_num : (-1 : ℤ) < 0)
    simpa [add_comm] using this
  rw [h] at hT
  exact zero_ne_one hT.2

/-- `w ≠ 0`。 -/
theorem wInf_ne_zero : wInf ≠ 0 := inv_ne_zero one_add_thetaInf_ne_zero

/-- `w = u/(1+u)`。 -/
theorem wInf_eq : wInf = uInf / (1 + uInf) := by
  have h1 : wInf * (thetaInf + 1) = 1 := by
    rw [wInf, inv_mul_cancel₀ one_add_thetaInf_ne_zero]
  have h2 : (uInf / (1 + uInf)) * (thetaInf + 1) = 1 := by
    have hu : uInf ≠ 0 := uInf_ne_zero
    have h1u : (1 + uInf) ≠ 0 := one_add_uInf_ne_zero
    rw [thetaInf, div_eq_mul_inv]
    field_simp
  exact mul_right_cancel₀ one_add_thetaInf_ne_zero (h1.trans h2.symm)

/-- **`θ+1` 的顶项**：`u^0`（`θ+1 = u^{−1}(1+u)`）。 -/
theorem hasTopTerm_one_add_thetaInf : HasTopTerm (thetaInf + 1) 0 := by
  have := hasTopTerm_one.add hasSupportLe_thetaInf (by norm_num : (-1 : ℤ) < 0)
  simpa [add_comm] using this

/-- `(θ+1)^m` 的支撑上界为 `0`。 -/
theorem hasSupportLe_one_add_theta_pow (m : ℕ) :
    HasSupportLe ((thetaInf + 1) ^ m) 0 :=
  (hasTopTerm_one_add_thetaInf.pow m).1

/-! ## `θ^n` 的顶项 -/

/-- `θ^n = u^{−n}` 的顶项为 `u^{−n}`。 -/
theorem hasTopTerm_thetaInf_pow (n : ℕ) : HasTopTerm (thetaInf ^ n) (-(n : ℤ)) := by
  constructor
  · intro k hk
    rw [thetaInf_pow_eq_single, HahnSeries.coeff_single_of_ne (by omega)]
  · rw [thetaInf_pow_eq_single, HahnSeries.coeff_single_same]

/-! ## 在 `w` 处求值的迭代多项式 -/

/-- 在任意 `z` 处求值 `C_{θ^n}`。 -/
noncomputable def iterEvalAt (z : KInf) (n : ℕ) : KInf :=
  (carlitzThetaIter n).eval z

/-- 迭代一步：`C_{θ^{n+1}}(z) = θ·C_{θ^n}(z) + C_{θ^n}(z)²`。 -/
theorem iterEvalAt_succ (z : KInf) (n : ℕ) :
    iterEvalAt z (n + 1) = thetaInf * iterEvalAt z n + iterEvalAt z n ^ 2 := by
  unfold iterEvalAt
  rw [carlitzThetaIter_succ, Polynomial.eval_comp, carlitzThetaPoly_eval]

/-! ## `(θ+1)^{2^n}·C_{θ^n}(w)` 的支撑上界 -/

/-- **归纳主体**：`(θ+1)^{2^n}·C_{θ^n}(w)` 的 `u`-支撑不超过 `0`。 -/
theorem hasSupportLe_shift_iterEvalAt_wInf (n : ℕ) :
    HasSupportLe ((thetaInf + 1) ^ (2 ^ n) * iterEvalAt wInf n) 0 := by
  induction n with
  | zero =>
      have h : (thetaInf + 1) ^ (2 ^ 0) * iterEvalAt wInf 0 = 1 := by
        rw [show (2 : ℕ) ^ 0 = 1 from rfl, pow_one]
        simp only [iterEvalAt, carlitzThetaIter_zero, Polynomial.eval_X, wInf]
        exact mul_inv_cancel₀ one_add_thetaInf_ne_zero
      rw [h]
      exact hasTopTerm_one.1
  | succ n ih =>
      -- `θ·(θ+1)^{2^n}` 的顶项为 `u^{−1}`
      have htheta : HasTopTerm (thetaInf * (thetaInf + 1) ^ (2 ^ n)) (-1) := by
        have := (hasTopTerm_one_add_thetaInf.pow (2 ^ n)).theta_mul
        simpa using this
      have hterm1 : HasSupportLe
          (thetaInf * (thetaInf + 1) ^ (2 ^ n)
            * ((thetaInf + 1) ^ (2 ^ n) * iterEvalAt wInf n)) (-1) := by
        have := htheta.1.mul ih
        simpa using this
      have hterm2 : HasSupportLe
          (((thetaInf + 1) ^ (2 ^ n) * iterEvalAt wInf n) ^ 2) 0 := by
        have := ih.mul ih
        simpa [pow_two] using this
      have hsum : HasSupportLe
          (thetaInf * (thetaInf + 1) ^ (2 ^ n)
              * ((thetaInf + 1) ^ (2 ^ n) * iterEvalAt wInf n)
            + ((thetaInf + 1) ^ (2 ^ n) * iterEvalAt wInf n) ^ 2) 0 := by
        have h := HasSupportLe.add (x := ((thetaInf + 1) ^ (2 ^ n) * iterEvalAt wInf n) ^ 2)
          (y := thetaInf * (thetaInf + 1) ^ (2 ^ n)
            * ((thetaInf + 1) ^ (2 ^ n) * iterEvalAt wInf n))
          (M := 0) (N := -1) hterm2 hterm1 (by norm_num)
        simpa [add_comm] using h
      have hstep : (thetaInf + 1) ^ (2 ^ (n + 1)) * iterEvalAt wInf (n + 1)
          = thetaInf * (thetaInf + 1) ^ (2 ^ n)
              * ((thetaInf + 1) ^ (2 ^ n) * iterEvalAt wInf n)
            + ((thetaInf + 1) ^ (2 ^ n) * iterEvalAt wInf n) ^ 2 := by
        rw [iterEvalAt_succ,
          show (2 : ℕ) ^ (n + 1) = 2 ^ n * 2 from pow_succ 2 n, pow_mul]
        ring
      rwa [hstep]

/-! ## 推广到 `C_B(w)` -/

/-- `F₂` 系数非零即 `1`，故单项求和中的系数可去掉。 -/
theorem algebraMap_coeff_mul_eval_iter {B : Polynomial (ZMod 2)} {n : ℕ}
    (hn : n ∈ B.support) (z : KInf) :
    algebraMap (ZMod 2) KInf (B.coeff n) * (carlitzThetaIter n).eval z
      = (carlitzThetaIter n).eval z := by
  have hne : B.coeff n ≠ 0 := Polynomial.mem_support_iff.mp hn
  rcases zmod_two_eq_zero_or_one (B.coeff n) with h0 | h1
  · exact absurd h0 hne
  · rw [h1, map_one, one_mul]

/-- **`(θ+1)^{2^{deg B}}·C_B(w)` 的支撑上界为 `0`**。 -/
theorem hasSupportLe_shift_carlitzPoly_wInf (B : Polynomial (ZMod 2)) :
    HasSupportLe ((thetaInf + 1) ^ (2 ^ B.natDegree) * (carlitzPoly B).eval wInf) 0 := by
  classical
  rw [eval_carlitzPoly, Polynomial.sum_def, Finset.mul_sum]
  apply hasSupportLe_finset_sum
  intro n hn
  rw [algebraMap_coeff_mul_eval_iter hn]
  have hnle : n ≤ B.natDegree := Polynomial.le_natDegree_of_mem_supp n hn
  have h2n : (2 : ℕ) ^ n ≤ 2 ^ B.natDegree :=
    Nat.pow_le_pow_right (by norm_num) hnle
  have hfac : (thetaInf + 1) ^ (2 ^ B.natDegree)
      = (thetaInf + 1) ^ (2 ^ B.natDegree - 2 ^ n) * (thetaInf + 1) ^ (2 ^ n) := by
    rw [← pow_add, Nat.sub_add_cancel h2n]
  rw [hfac, mul_assoc]
  exact (hasSupportLe_one_add_theta_pow (2 ^ B.natDegree - 2 ^ n)).mul
    (hasSupportLe_shift_iterEvalAt_wInf n)

/-! ## `θ` 上非零多项式求值非零 -/

/-- 非零多项式在 `θ` 处求值非零（`θ` 在 `F₂` 上超越）。 -/
theorem aeval_thetaInf_ne_zero {P : Polynomial (ZMod 2)} (hP : P ≠ 0) :
    Polynomial.aeval thetaInf P ≠ 0 := by
  intro h0
  have h := transcendental_thetaInf
  rw [transcendental_iff] at h
  exact hP (h P h0)

/-! ## 主定理：`F₂[θ]`-线性无关 -/

/-- **二元实例的线性无关**：`A(θ)λ₁ + B(θ)λ₂ = 0 ⇒ A = B = 0`。 -/
theorem carlitzBinary_linearIndependent (A B : Polynomial (ZMod 2))
    (h : Polynomial.aeval thetaInf A * logTheta₁
      + Polynomial.aeval thetaInf B * logTheta₂ = 0) :
    A = 0 ∧ B = 0 := by
  have hlog₁ : expCarlitzEval logTheta₁ = uInf := expCarlitzEval_logTheta₁
  have hlog₂ : expCarlitzEval logTheta₂ = wInf := by
    rw [expCarlitzEval_logTheta₂, wInf_eq]
  rcases eq_or_ne A 0 with hA | hA
  · subst hA
    rcases eq_or_ne B 0 with hB | hB
    · exact ⟨rfl, hB⟩
    · -- `B(θ)λ₂ = 0`，但 `λ₂ ≠ 0`
      have hBθ : Polynomial.aeval thetaInf B ≠ 0 := aeval_thetaInf_ne_zero hB
      have hzero : logTheta₂ = 0 := by
        simp only [map_zero, zero_mul, zero_add] at h
        exact (mul_eq_zero.mp h).resolve_left hBθ
      have hw : wInf = 0 := by rw [← hlog₂, hzero, expCarlitzEval_zero]
      exact absurd hw wInf_ne_zero
  · rcases eq_or_ne B 0 with hB | hB
    · -- `A(θ)λ₁ = 0`，但 `λ₁ ≠ 0`
      subst hB
      have hAθ : Polynomial.aeval thetaInf A ≠ 0 := aeval_thetaInf_ne_zero hA
      have hzero : logTheta₁ = 0 := by
        simp only [map_zero, zero_mul, add_zero] at h
        exact (mul_eq_zero.mp h).resolve_left hAθ
      have hu : uInf = 0 := by rw [← hlog₁, hzero, expCarlitzEval_zero]
      exact absurd hu uInf_ne_zero
    · -- 两者非零：施用 `e_C` 得 `C_A(u) + C_B(w) = 0`
      have hsum : (carlitzPoly A).eval uInf + (carlitzPoly B).eval wInf = 0 := by
        have hmain := congrArg expCarlitzEval h
        rw [expCarlitzEval_add, expCarlitzEval_aeval_mul, expCarlitzEval_aeval_mul,
          hlog₁, hlog₂, expCarlitzEval_zero] at hmain
        exact hmain
      -- 第一项：`θ^{2^d}·C_A(u)` 的顶项为 `u^0`
      have hX : HasTopTerm (thetaInf ^ (2 ^ A.natDegree) * (carlitzPoly A).eval uInf) 0 := by
        have hp : HasTopTerm (thetaInf ^ (2 ^ A.natDegree))
            (-(((2 ^ A.natDegree : ℕ) : ℤ))) := hasTopTerm_thetaInf_pow (2 ^ A.natDegree)
        have hc : HasTopTerm ((carlitzPoly A).eval uInf)
            (((2 ^ A.natDegree : ℕ) : ℤ)) := hasTopTerm_eval_carlitzPoly A hA
        have := hp.mul hc
        simpa using this
      -- 第二项：`(θ+1)^{2^e}·C_B(w)` 的支撑不超过 `0`
      have hY : HasSupportLe
          ((thetaInf + 1) ^ (2 ^ B.natDegree) * (carlitzPoly B).eval wInf) 0 :=
        hasSupportLe_shift_carlitzPoly_wInf B
      have h1 : HasTopTerm ((thetaInf + 1) ^ (2 ^ B.natDegree)) 0 := by
        simpa using hasTopTerm_one_add_thetaInf.pow (2 ^ B.natDegree)
      have hterm1 : HasTopTerm
          ((thetaInf + 1) ^ (2 ^ B.natDegree)
            * (thetaInf ^ (2 ^ A.natDegree) * (carlitzPoly A).eval uInf)) 0 := by
        have := h1.mul hX
        simpa using this
      have hterm2 : HasSupportLe
          (thetaInf ^ (2 ^ A.natDegree)
            * ((thetaInf + 1) ^ (2 ^ B.natDegree) * (carlitzPoly B).eval wInf))
          (-(((2 ^ A.natDegree : ℕ) : ℤ))) := by
        have := (hasTopTerm_thetaInf_pow (2 ^ A.natDegree)).1.mul hY
        simpa using this
      -- 同乘 `θ^{2^d}(θ+1)^{2^e}` 后比较 `u^0` 系数
      have hmul : thetaInf ^ (2 ^ A.natDegree) * (thetaInf + 1) ^ (2 ^ B.natDegree)
          * ((carlitzPoly A).eval uInf + (carlitzPoly B).eval wInf) = 0 := by
        rw [hsum, mul_zero]
      have hzero : (thetaInf + 1) ^ (2 ^ B.natDegree)
            * (thetaInf ^ (2 ^ A.natDegree) * (carlitzPoly A).eval uInf)
          + thetaInf ^ (2 ^ A.natDegree)
            * ((thetaInf + 1) ^ (2 ^ B.natDegree) * (carlitzPoly B).eval wInf) = 0 := by
        rw [← hmul]
        ring
      have hcoeff := congrArg (fun t : KInf => t.coeff (0 : ℤ)) hzero
      rw [HahnSeries.coeff_add, hterm1.2, hterm2 0 (by
        have h2 : (0 : ℤ) < ((2 ^ A.natDegree : ℕ) : ℤ) := by positivity
        omega)] at hcoeff
      simp at hcoeff

/-! ## 提升到 `k = F₂(θ)` -/

/-- `k = F₂(θ)` 的元素可写成 `r(θ)/s(θ)`，且分母多项式可取非零。 -/
theorem exists_denom_ne_zero_of_mem_adjoin {c : KInf}
    (hc : c ∈ IntermediateField.adjoin (ZMod 2) ({thetaInf} : Set KInf)) :
    ∃ r s : Polynomial (ZMod 2), s ≠ 0 ∧
      c = Polynomial.aeval thetaInf r / Polynomial.aeval thetaInf s := by
  obtain ⟨r, s, hrs⟩ :=
    (IntermediateField.mem_adjoin_simple_iff (F := ZMod 2) (α := thetaInf) c).mp hc
  by_cases hs : s = 0
  · exact ⟨0, 1, one_ne_zero, by rw [hrs, hs]; simp⟩
  · exact ⟨r, s, hs, hrs⟩

/-- **二元实例在 `k = F₂(θ)` 上的线性无关**。 -/
theorem carlitzBinary_linearIndependent_adjoin
    (c₁ c₂ : KInf)
    (h₁ : c₁ ∈ IntermediateField.adjoin (ZMod 2) ({thetaInf} : Set KInf))
    (h₂ : c₂ ∈ IntermediateField.adjoin (ZMod 2) ({thetaInf} : Set KInf))
    (h : c₁ * logTheta₁ + c₂ * logTheta₂ = 0) :
    c₁ = 0 ∧ c₂ = 0 := by
  obtain ⟨r₁, s₁, hs₁, hc₁⟩ := exists_denom_ne_zero_of_mem_adjoin h₁
  obtain ⟨r₂, s₂, hs₂, hc₂⟩ := exists_denom_ne_zero_of_mem_adjoin h₂
  have hs₁θ : Polynomial.aeval thetaInf s₁ ≠ 0 := aeval_thetaInf_ne_zero hs₁
  have hs₂θ : Polynomial.aeval thetaInf s₂ ≠ 0 := aeval_thetaInf_ne_zero hs₂
  -- 清分母：乘 `s₁(θ)·s₂(θ)`
  have h' : Polynomial.aeval thetaInf (r₁ * s₂) * logTheta₁
      + Polynomial.aeval thetaInf (r₂ * s₁) * logTheta₂ = 0 := by
    rw [hc₁, hc₂] at h
    have hmul := congrArg
      (fun t => (Polynomial.aeval thetaInf s₁ * Polynomial.aeval thetaInf s₂) * t) h
    rw [mul_add, mul_zero] at hmul
    have e1 : (Polynomial.aeval thetaInf s₁ * Polynomial.aeval thetaInf s₂)
          * (Polynomial.aeval thetaInf r₁ / Polynomial.aeval thetaInf s₁ * logTheta₁)
        = Polynomial.aeval thetaInf (r₁ * s₂) * logTheta₁ := by
      rw [map_mul]
      calc Polynomial.aeval thetaInf s₁ * Polynomial.aeval thetaInf s₂
            * (Polynomial.aeval thetaInf r₁ / Polynomial.aeval thetaInf s₁ * logTheta₁)
          = Polynomial.aeval thetaInf s₂
              * (Polynomial.aeval thetaInf s₁
                * (Polynomial.aeval thetaInf r₁ / Polynomial.aeval thetaInf s₁))
              * logTheta₁ := by ring
        _ = Polynomial.aeval thetaInf s₂ * Polynomial.aeval thetaInf r₁ * logTheta₁ := by
              rw [mul_div_cancel₀ _ hs₁θ]
        _ = Polynomial.aeval thetaInf r₁ * Polynomial.aeval thetaInf s₂ * logTheta₁ := by
              ring
    have e2 : (Polynomial.aeval thetaInf s₁ * Polynomial.aeval thetaInf s₂)
          * (Polynomial.aeval thetaInf r₂ / Polynomial.aeval thetaInf s₂ * logTheta₂)
        = Polynomial.aeval thetaInf (r₂ * s₁) * logTheta₂ := by
      rw [map_mul]
      calc Polynomial.aeval thetaInf s₁ * Polynomial.aeval thetaInf s₂
            * (Polynomial.aeval thetaInf r₂ / Polynomial.aeval thetaInf s₂ * logTheta₂)
          = Polynomial.aeval thetaInf s₁
              * (Polynomial.aeval thetaInf s₂
                * (Polynomial.aeval thetaInf r₂ / Polynomial.aeval thetaInf s₂))
              * logTheta₂ := by ring
        _ = Polynomial.aeval thetaInf s₁ * Polynomial.aeval thetaInf r₂ * logTheta₂ := by
              rw [mul_div_cancel₀ _ hs₂θ]
        _ = Polynomial.aeval thetaInf r₂ * Polynomial.aeval thetaInf s₁ * logTheta₂ := by
              ring
    rw [e1, e2] at hmul
    exact hmul
  obtain ⟨hA, hB⟩ := carlitzBinary_linearIndependent (r₁ * s₂) (r₂ * s₁) h'
  have hr₁ : r₁ = 0 := by
    rcases mul_eq_zero.mp hA with h | h
    · exact h
    · exact absurd h hs₂
  have hr₂ : r₂ = 0 := by
    rcases mul_eq_zero.mp hB with h | h
    · exact h
    · exact absurd h hs₁
  exact ⟨by rw [hc₁, hr₁]; simp, by rw [hc₂, hr₂]; simp⟩

end Omega
end Positive
end FormalDerivativeSchanuel
