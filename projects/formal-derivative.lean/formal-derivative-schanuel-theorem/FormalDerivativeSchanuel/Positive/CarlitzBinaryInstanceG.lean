import FormalDerivativeSchanuel.Positive.CarlitzModulePolyTopG
import FormalDerivativeSchanuel.Positive.CarlitzComposeAnalytic

/-!
# 一般素数幂 `q = p^f` 的二元实例（25 号 · 「验收按所有 q」）

把 `q = 2` 的二元实例（`CarlitzBinaryInstance` + `CarlitzBinaryIndependent`）
推广到任意有限域 `F`（`q = #F = p^f`）：

* `λ₁ = log_C(u)`、`λ₂ = log_C(w)`，其中 `u = 1/θ`、`w = 1/(θ+1)`；
* 赋值：`v(u) = v(w) = exp(−1)`，故两个对数点都在闭球 `v ≤ exp 1` 内，
  由闭球右逆得 `e_C(λ₁) = u`、`e_C(λ₂) = w`；
* `θ` 在 `F` 上超越（底项演算：`aeval θ P` 的底项为 `u^{−deg P}`，
  系数为首项系数，非零）；
* 线性无关：`A(θ)λ₁ + B(θ)λ₂ = 0 ⇒ A = B = 0`（顶项/pole 比较：
  乘 `θ^{q^d}(θ+1)^{q^e}` 后第一项顶项为 `u^0`，第二项支撑 `≤ −q^d < 0`）；
* 提升到 `k = F(θ)`：清分母化归多项式情形。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace OmegaGen

open Polynomial HahnSeries

variable (F : Type*) [Field F] [Fintype F]
variable (p f : ℕ) [Fact (Nat.Prime p)] [CharP F p]

/-! ## 赋值 -/

/-- `v(u) = exp(−1)`。 -/
theorem v_uG_eq : Valued.v (uG F) = (WithZero.exp (-1) : WithZero (Multiplicative ℤ)) := by
  simpa using v_uG_pow F 1

/-- `v(θ+1) = exp 1`。 -/
theorem v_one_add_thetaG :
    Valued.v (thetaG F + 1) = (WithZero.exp 1 : WithZero (Multiplicative ℤ)) := by
  have hne : Valued.v (thetaG F) ≠ Valued.v (1 : LaurentSeries F) := by
    rw [v_thetaG F, Valuation.map_one]
    intro h
    have h' : (1 : ℤ) = 0 := by
      apply WithZero.exp_inj.mp
      rwa [WithZero.exp_zero]
    norm_num at h'
  rw [Valuation.map_add_of_distinct_val
    (v := (Valued.v : Valuation (LaurentSeries F) (WithZero (Multiplicative ℤ)))) hne,
    v_thetaG F, Valuation.map_one, max_eq_left]
  rw [show (1 : WithZero (Multiplicative ℤ)) = WithZero.exp (0 : ℤ) from
    WithZero.exp_zero.symm]
  exact WithZero.exp_le_exp.mpr (by norm_num)

/-- `v(w) = exp(−1)`（`w = 1/(θ+1)`）。 -/
theorem v_wG_eq : Valued.v (wG (F := F)) = (WithZero.exp (-1) : WithZero (Multiplicative ℤ)) := by
  rw [wG, map_inv₀, v_one_add_thetaG F, ← WithZero.exp_neg]

/-- `w ≠ 0`。 -/
theorem wG_ne_zero : wG (F := F) ≠ 0 := inv_ne_zero (one_add_thetaG_ne_zero (F := F))

/-- `v(u) ≤ exp 1`。 -/
theorem uG_mem_ball : Valued.v (uG F) ≤ WithZero.exp 1 := by
  rw [v_uG_eq F]
  exact WithZero.exp_le_exp.mpr (by norm_num)

/-- `v(w) ≤ exp 1`。 -/
theorem wG_mem_ball : Valued.v (wG (F := F)) ≤ WithZero.exp 1 := by
  rw [v_wG_eq F]
  exact WithZero.exp_le_exp.mpr (by norm_num)

/-! ## 对数点与代数指数值 -/

/-- `λ₁ = log_C(u) = log_C(1/θ)`。 -/
noncomputable def lamG₁ : LaurentSeries F := logCarlitzEval F (uG F)

/-- `λ₂ = log_C(w) = log_C(1/(θ+1))`。 -/
noncomputable def lamG₂ : LaurentSeries F := logCarlitzEval F (wG (F := F))

/-- **代数指数值**：`e_C(λ₁) = u = 1/θ`。 -/
theorem expCarlitzEvalG_lamG₁ (hf : 1 ≤ f) (hcard : Fintype.card F = p ^ f) :
    expCarlitzEvalG F (lamG₁ F) = uG F :=
  expCarlitzEvalG_logCarlitzEval F p f hf hcard (uG_mem_ball F)

/-- **代数指数值**：`e_C(λ₂) = w = 1/(θ+1)`。 -/
theorem expCarlitzEvalG_lamG₂ (hf : 1 ≤ f) (hcard : Fintype.card F = p ^ f) :
    expCarlitzEvalG F (lamG₂ F) = wG (F := F) :=
  expCarlitzEvalG_logCarlitzEval F p f hf hcard (wG_mem_ball F)

/-! ## 指数值属于 `k = F(θ)` -/

/-- 指数值 `u = 1/θ` 属于 `k = F(θ)`。 -/
theorem uG_mem_adjoin :
    uG F ∈ IntermediateField.adjoin F ({thetaG F} : Set (LaurentSeries F)) := by
  have hθ : thetaG F ∈ IntermediateField.adjoin F ({thetaG F} : Set (LaurentSeries F)) :=
    IntermediateField.subset_adjoin F ({thetaG F} : Set (LaurentSeries F))
      (Set.mem_singleton (thetaG F))
  have hu : uG F = (thetaG F)⁻¹ := by
    rw [thetaG, inv_inv]
  rw [hu]
  exact IntermediateField.inv_mem
    (IntermediateField.adjoin F ({thetaG F} : Set (LaurentSeries F))) hθ

/-- 指数值 `w = 1/(θ+1)` 属于 `k = F(θ)`。 -/
theorem wG_mem_adjoin :
    wG (F := F) ∈ IntermediateField.adjoin F ({thetaG F} : Set (LaurentSeries F)) := by
  have hθ : thetaG F ∈ IntermediateField.adjoin F ({thetaG F} : Set (LaurentSeries F)) :=
    IntermediateField.subset_adjoin F ({thetaG F} : Set (LaurentSeries F))
      (Set.mem_singleton (thetaG F))
  have h1 : (1 : LaurentSeries F) ∈
      IntermediateField.adjoin F ({thetaG F} : Set (LaurentSeries F)) := one_mem _
  have h : thetaG F + 1 ∈
      IntermediateField.adjoin F ({thetaG F} : Set (LaurentSeries F)) := add_mem hθ h1
  exact IntermediateField.inv_mem
    (IntermediateField.adjoin F ({thetaG F} : Set (LaurentSeries F))) h

/-! ## `θ` 在 `F` 上超越 -/

section Bottom

variable {F' : Type*} [Field F'] [Fintype F']

/-- 支撑下界：`x` 在 `u^k`（`k < N`）处系数为零。 -/
def HasSupportGeG (x : LaurentSeries F') (N : ℤ) : Prop :=
  ∀ k : ℤ, k < N → x.coeff k = 0

/-- 底项：支撑下界为 `N`，且 `u^N` 处系数非零。 -/
def HasBottomG (x : LaurentSeries F') (N : ℤ) : Prop :=
  HasSupportGeG x N ∧ x.coeff N ≠ 0

theorem hasSupportGeG_zero (N : ℤ) : HasSupportGeG (0 : LaurentSeries F') N := by
  intro k _
  simp

theorem HasSupportGeG.mono {x : LaurentSeries F'} {M N : ℤ}
    (h : HasSupportGeG x M) (hNM : N ≤ M) : HasSupportGeG x N :=
  fun k hk => h k (lt_of_lt_of_le hk hNM)

/-- **支撑下界对乘法**。 -/
theorem HasSupportGeG.mul {x y : LaurentSeries F'} {M N : ℤ}
    (hx : HasSupportGeG x M) (hy : HasSupportGeG y N) :
    HasSupportGeG (x * y) (M + N) := by
  intro k hk
  by_contra hk0
  have hmem : k ∈ (x * y).support := (mem_support _ _).mpr hk0
  have hsub := support_mul_subset (x := x) (y := y) hmem
  rw [Set.mem_add] at hsub
  obtain ⟨i, hi, j, hj, hij⟩ := hsub
  have hiM : M ≤ i := by
    by_contra h
    exact (mem_support x i).mp hi (hx i (lt_of_not_ge h))
  have hjN : N ≤ j := by
    by_contra h
    exact (mem_support y j).mp hj (hy j (lt_of_not_ge h))
  omega

/-- **底项相乘**：指数相加、底项系数相乘非零。 -/
theorem HasBottomG.mul {x y : LaurentSeries F'} {M N : ℤ}
    (hx : HasBottomG x M) (hy : HasBottomG y N) : HasBottomG (x * y) (M + N) := by
  refine ⟨hx.1.mul hy.1, ?_⟩
  rw [HahnSeries.coeff_mul]
  have hsingle : ∀ ij ∈ Finset.antidiagonal x.isPWO_support y.isPWO_support (M + N),
      x.coeff ij.1 * y.coeff ij.2
        = if ij = (M, N) then x.coeff M * y.coeff N else 0 := by
    rintro ⟨i, j⟩ hij
    rw [Finset.mem_antidiagonal] at hij
    obtain ⟨hi, hj, hsum⟩ := hij
    by_cases hiM : i = M
    · subst hiM
      have hjN : j = N := by omega
      subst hjN
      rw [if_pos rfl]
    · have hle : M ≤ i := by
        by_contra h
        exact (mem_support x i).mp hi (hx.1 i (lt_of_not_ge h))
      have hjN : j < N := by omega
      rw [hy.1 j hjN, mul_zero]
      simp [hiM]
  have hmem : (M, N) ∈ Finset.antidiagonal x.isPWO_support y.isPWO_support (M + N) := by
    rw [Finset.mem_antidiagonal]
    exact ⟨(mem_support x M).mpr hx.2, (mem_support y N).mpr hy.2, rfl⟩
  rw [Finset.sum_congr rfl hsingle, Finset.sum_eq_single (M, N)]
  · simp only [ite_true]
    exact mul_ne_zero hx.2 hy.2
  · intro ij _ hne
    simp [hne]
  · intro hnotin
    exact absurd hmem hnotin

/-- **支撑下界对加法**：取较小的界。 -/
theorem HasSupportGeG.add {x y : LaurentSeries F'} {M N : ℤ}
    (hx : HasSupportGeG x M) (hy : HasSupportGeG y N) (hMN : M ≤ N) :
    HasSupportGeG (x + y) M := by
  intro k hk
  rw [HahnSeries.coeff_add, hx k hk]
  rw [hy k (lt_of_lt_of_le hk hMN), add_zero]

/-- **底项对加法**：较小底项不被较高支撑项影响。 -/
theorem HasBottomG.add {x y : LaurentSeries F'} {M N : ℤ}
    (hx : HasBottomG x M) (hy : HasSupportGeG y N) (hMN : M < N) :
    HasBottomG (x + y) M := by
  refine ⟨hx.1.add hy (le_of_lt hMN), ?_⟩
  rw [HahnSeries.coeff_add, hy M hMN, add_zero]
  exact hx.2

/-- **非零标量乘保持底项**。 -/
theorem HasBottomG.const_mul {x : LaurentSeries F'} {M : ℤ} (hx : HasBottomG x M) {c : F'}
    (hc : c ≠ 0) : HasBottomG (algebraMap F' (LaurentSeries F') c * x) M := by
  have hC : algebraMap F' (LaurentSeries F') c = single (0 : ℤ) c := by
    rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
  constructor
  · intro k hk
    rw [hC, HahnSeries.coeff_single_mul, sub_zero, hx.1 k hk, mul_zero]
  · rw [hC, HahnSeries.coeff_single_mul, sub_zero]
    exact mul_ne_zero hc hx.2

/-- `θ^n = u^{−n}`（单项）。 -/
theorem thetaG_pow_eq_single (n : ℕ) :
    thetaG F' ^ n = single (-(n : ℤ)) (1 : F') := by
  induction n with
  | zero => simp
  | succ n ih =>
      have harg : (-(n : ℤ)) + (-1) = -(((n + 1 : ℕ)) : ℤ) := by
        push_cast
        ring
      rw [pow_succ, ih, thetaG_eq_single, HahnSeries.single_mul_single, harg]
      simp

/-- `θ^n` 的底项为 `u^{−n}`。 -/
theorem hasBottomG_thetaG_pow (n : ℕ) :
    HasBottomG (thetaG F' ^ n) (-(n : ℤ)) := by
  constructor
  · intro k hk
    rw [thetaG_pow_eq_single n, HahnSeries.coeff_single_of_ne (by omega)]
  · rw [thetaG_pow_eq_single n, HahnSeries.coeff_single_same]
    exact one_ne_zero

/-- **有限和的支撑下界**。 -/
theorem hasSupportGeG_finset_sum {ι : Type*} (s : Finset ι) (g : ι → LaurentSeries F')
    (M : ℤ) (h : ∀ i ∈ s, HasSupportGeG (g i) M) :
    HasSupportGeG (∑ i ∈ s, g i) M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasSupportGeG_zero M
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a s)).add
        (ih (fun i hi => h i (Finset.mem_insert_of_mem hi))) le_rfl

/-- **求值展开**：`aeval θ P = Σ_{n∈supp P} a_n·θ^n`。 -/
theorem aeval_thetaG_sum (P : Polynomial F') :
    Polynomial.aeval (thetaG F') P
      = P.sum (fun n a => algebraMap F' (LaurentSeries F') a * thetaG F' ^ n) := by
  classical
  induction P using Polynomial.induction_on' with
  | add A B hA hB =>
      rw [Polynomial.aeval_add, hA, hB]
      exact (Polynomial.sum_add_index A B
        (fun n a => algebraMap F' (LaurentSeries F') a * thetaG F' ^ n)
        (fun n => by simp) (fun n a b => by simp [map_add, add_mul])).symm
  | monomial n a =>
      rw [Polynomial.aeval_monomial]
      rw [Polynomial.sum_monomial_index _ _ (by simp)]

/-- **`aeval θ P` 的底项**：`u^{−deg P}`（`P ≠ 0`）。 -/
theorem hasBottomG_aeval_thetaG (P : Polynomial F') (hP : P ≠ 0) :
    HasBottomG (Polynomial.aeval (thetaG F') P) (-(P.natDegree : ℤ)) := by
  classical
  set d : ℕ := P.natDegree with hd
  rw [aeval_thetaG_sum, Polynomial.sum_def]
  have hdmem : d ∈ P.support := by
    rw [Polynomial.mem_support_iff, hd, Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hP
  have hsplit : (∑ n ∈ P.support,
        algebraMap F' (LaurentSeries F') (P.coeff n) * thetaG F' ^ n)
      = algebraMap F' (LaurentSeries F') (P.coeff d) * thetaG F' ^ d
        + ∑ n ∈ P.support.erase d,
            algebraMap F' (LaurentSeries F') (P.coeff n) * thetaG F' ^ n := by
    rw [← Finset.sum_erase_add _ _ hdmem]
    ring
  rw [hsplit]
  have hbot : HasBottomG (algebraMap F' (LaurentSeries F') (P.coeff d) * thetaG F' ^ d)
      (-(d : ℤ)) :=
    (hasBottomG_thetaG_pow d).const_mul (Polynomial.mem_support_iff.mp hdmem)
  have hrest : HasSupportGeG
      (∑ n ∈ P.support.erase d,
        algebraMap F' (LaurentSeries F') (P.coeff n) * thetaG F' ^ n)
      ((-(d : ℤ)) + 1) := by
    apply hasSupportGeG_finset_sum
    intro n hn
    rw [Finset.mem_erase] at hn
    obtain ⟨hnd, hnsupp⟩ := hn
    have hnle : n ≤ d := Polynomial.le_natDegree_of_mem_supp n hnsupp
    have hnlt : n < d := lt_of_le_of_ne hnle hnd
    have hle : (-(d : ℤ)) + 1 ≤ -(n : ℤ) := by
      have h' : (n : ℤ) + 1 ≤ (d : ℤ) := by exact_mod_cast hnlt
      linarith
    exact ((hasBottomG_thetaG_pow n).const_mul
      (Polynomial.mem_support_iff.mp hnsupp)).1.mono hle
  exact hbot.add hrest (by omega)

/-- **`θ` 在 `F` 上超越**。 -/
theorem transcendental_thetaG : Transcendental F' (thetaG F') := by
  rw [transcendental_iff]
  intro P hPzero
  by_contra hP
  have hbot := hasBottomG_aeval_thetaG P hP
  have h : (0 : LaurentSeries F').coeff (-(P.natDegree : ℤ)) ≠ 0 := by
    rw [← hPzero]
    exact hbot.2
  exact h (by simp)

/-- 非零多项式在 `θ` 处求值非零。 -/
theorem aeval_thetaG_ne_zero {P : Polynomial F'} (hP : P ≠ 0) :
    Polynomial.aeval (thetaG F') P ≠ 0 := by
  intro h0
  exact hP ((transcendental_iff.mp transcendental_thetaG) P h0)

end Bottom

/-! ## 主定理：`F[θ]`-线性无关 -/

/-- **二元实例的线性无关**：`A(θ)λ₁ + B(θ)λ₂ = 0 ⇒ A = B = 0`。 -/
theorem carlitzBinary_linearIndependent_G (hf : 1 ≤ f)
    (hcard : Fintype.card F = p ^ f) (A B : Polynomial F)
    (h : Polynomial.aeval (thetaG F) A * lamG₁ F
      + Polynomial.aeval (thetaG F) B * lamG₂ F = 0) :
    A = 0 ∧ B = 0 := by
  have hlog₁ : expCarlitzEvalG F (lamG₁ F) = uG F := expCarlitzEvalG_lamG₁ F p f hf hcard
  have hlog₂ : expCarlitzEvalG F (lamG₂ F) = wG (F := F) := expCarlitzEvalG_lamG₂ F p f hf hcard
  rcases eq_or_ne A 0 with hA | hA
  · subst hA
    rcases eq_or_ne B 0 with hB | hB
    · exact ⟨rfl, hB⟩
    · -- `B(θ)λ₂ = 0`，但 `λ₂ ≠ 0`
      have hBθ : Polynomial.aeval (thetaG F) B ≠ 0 := aeval_thetaG_ne_zero (F' := F) hB
      have hzero : lamG₂ F = 0 := by
        simp only [map_zero, zero_mul, zero_add] at h
        exact (mul_eq_zero.mp h).resolve_left hBθ
      have hw : wG (F := F) = 0 := by rw [← hlog₂, hzero, expCarlitzEvalG_zero]
      exact absurd hw (wG_ne_zero F)
  · rcases eq_or_ne B 0 with hB | hB
    · -- `A(θ)λ₁ = 0`，但 `λ₁ ≠ 0`
      subst hB
      have hAθ : Polynomial.aeval (thetaG F) A ≠ 0 := aeval_thetaG_ne_zero (F' := F) hA
      have hzero : lamG₁ F = 0 := by
        simp only [map_zero, zero_mul, add_zero] at h
        exact (mul_eq_zero.mp h).resolve_left hAθ
      have hu : uG F = 0 := by rw [← hlog₁, hzero, expCarlitzEvalG_zero]
      exact absurd hu (uG_ne_zero F)
    · -- 两者非零：施用 `e_C` 得 `C_A(u) + C_B(w) = 0`
      have hsum : (carlitzPolyG F A).eval (uG F) + (carlitzPolyG F B).eval (wG (F := F)) = 0 := by
        have hmain := congrArg (expCarlitzEvalG F) h
        rw [expCarlitzEvalG_add F p f hcard, expCarlitzEvalG_aeval_mul F p f hcard,
          expCarlitzEvalG_aeval_mul F p f hcard, hlog₁, hlog₂,
          expCarlitzEvalG_zero] at hmain
        exact hmain
      -- 第一项：`θ^{q^d}·C_A(u)` 的顶项为 `u^0`
      have hX : HasTopG
          (thetaG F ^ (Fintype.card F ^ A.natDegree)
            * (carlitzPolyG F A).eval (uG F)) 0 := by
        have h := ((hasTopG_thetaG (F := F)).pow (Fintype.card F ^ A.natDegree)).mul
          (hasTopG_eval_carlitzPolyG (F := F) A hA)
        convert h using 2
        push_cast
        ring
      -- 第二项：`(θ+1)^{q^e}·C_B(w)` 的支撑不超过 `0`
      have hY : HasSupportLeG
          ((thetaG F + 1) ^ (Fintype.card F ^ B.natDegree)
            * (carlitzPolyG F B).eval (wG (F := F))) 0 :=
        hasSupportLeG_shift_carlitzPolyG_wG (F := F) B
      have h1 : HasTopG ((thetaG F + 1) ^ (Fintype.card F ^ B.natDegree)) 0 := by
        simpa using (hasTopG_one_add_thetaG (F := F)).pow (Fintype.card F ^ B.natDegree)
      have hterm1 : HasTopG
          ((thetaG F + 1) ^ (Fintype.card F ^ B.natDegree)
            * (thetaG F ^ (Fintype.card F ^ A.natDegree)
              * (carlitzPolyG F A).eval (uG F))) 0 := by
        have h := h1.mul hX
        simpa using h
      have hterm2 : HasSupportLeG
          (thetaG F ^ (Fintype.card F ^ A.natDegree)
            * ((thetaG F + 1) ^ (Fintype.card F ^ B.natDegree)
              * (carlitzPolyG F B).eval (wG (F := F))))
          (-(((Fintype.card F ^ A.natDegree : ℕ) : ℤ))) := by
        have h := ((hasTopG_thetaG (F := F)).pow (Fintype.card F ^ A.natDegree)).1.mul hY
        convert h using 2
        push_cast
        ring
      -- 同乘 `θ^{q^d}(θ+1)^{q^e}` 后比较 `u^0` 系数
      have hmul : thetaG F ^ (Fintype.card F ^ A.natDegree)
            * (thetaG F + 1) ^ (Fintype.card F ^ B.natDegree)
            * ((carlitzPolyG F A).eval (uG F) + (carlitzPolyG F B).eval (wG (F := F))) = 0 := by
        rw [hsum, mul_zero]
      have hzero : (thetaG F + 1) ^ (Fintype.card F ^ B.natDegree)
            * (thetaG F ^ (Fintype.card F ^ A.natDegree)
              * (carlitzPolyG F A).eval (uG F))
          + thetaG F ^ (Fintype.card F ^ A.natDegree)
            * ((thetaG F + 1) ^ (Fintype.card F ^ B.natDegree)
              * (carlitzPolyG F B).eval (wG (F := F))) = 0 := by
        rw [← hmul]
        ring
      have hneg : -(((Fintype.card F ^ A.natDegree : ℕ) : ℤ)) < 0 := by
        have h2 : (0 : ℤ) < ((Fintype.card F ^ A.natDegree : ℕ) : ℤ) := by positivity
        omega
      have hcoeff := congrArg (fun t : LaurentSeries F => t.coeff (0 : ℤ)) hzero
      rw [HahnSeries.coeff_add, hterm2 0 hneg, add_zero] at hcoeff
      exact False.elim (hterm1.2 hcoeff)

/-! ## 提升到 `k = F(θ)` -/

/-- `k = F(θ)` 的元素可写成 `r(θ)/s(θ)`，且分母多项式可取非零。 -/
theorem exists_denom_ne_zero_of_mem_adjoin_G {c : LaurentSeries F}
    (hc : c ∈ IntermediateField.adjoin F ({thetaG F} : Set (LaurentSeries F))) :
    ∃ r s : Polynomial F, s ≠ 0 ∧
      c = Polynomial.aeval (thetaG F) r / Polynomial.aeval (thetaG F) s := by
  obtain ⟨r, s, hrs⟩ :=
    (IntermediateField.mem_adjoin_simple_iff (F := F) (α := thetaG F) c).mp hc
  by_cases hs : s = 0
  · exact ⟨0, 1, one_ne_zero, by rw [hrs, hs]; simp⟩
  · exact ⟨r, s, hs, hrs⟩

/-- **二元实例在 `k = F(θ)` 上的线性无关**。 -/
theorem carlitzBinary_linearIndependent_adjoin_G (hf : 1 ≤ f)
    (hcard : Fintype.card F = p ^ f) (c₁ c₂ : LaurentSeries F)
    (h₁ : c₁ ∈ IntermediateField.adjoin F ({thetaG F} : Set (LaurentSeries F)))
    (h₂ : c₂ ∈ IntermediateField.adjoin F ({thetaG F} : Set (LaurentSeries F)))
    (h : c₁ * lamG₁ F + c₂ * lamG₂ F = 0) :
    c₁ = 0 ∧ c₂ = 0 := by
  obtain ⟨r₁, s₁, hs₁, hc₁⟩ := exists_denom_ne_zero_of_mem_adjoin_G F h₁
  obtain ⟨r₂, s₂, hs₂, hc₂⟩ := exists_denom_ne_zero_of_mem_adjoin_G F h₂
  have hs₁θ : Polynomial.aeval (thetaG F) s₁ ≠ 0 := aeval_thetaG_ne_zero (F' := F) hs₁
  have hs₂θ : Polynomial.aeval (thetaG F) s₂ ≠ 0 := aeval_thetaG_ne_zero (F' := F) hs₂
  -- 清分母：乘 `s₁(θ)·s₂(θ)`
  have h' : Polynomial.aeval (thetaG F) (r₁ * s₂) * lamG₁ F
      + Polynomial.aeval (thetaG F) (r₂ * s₁) * lamG₂ F = 0 := by
    rw [hc₁, hc₂] at h
    have hmul := congrArg
      (fun t => (Polynomial.aeval (thetaG F) s₁ * Polynomial.aeval (thetaG F) s₂) * t) h
    rw [mul_add, mul_zero] at hmul
    have e1 : (Polynomial.aeval (thetaG F) s₁ * Polynomial.aeval (thetaG F) s₂)
          * (Polynomial.aeval (thetaG F) r₁ / Polynomial.aeval (thetaG F) s₁
            * lamG₁ F)
        = Polynomial.aeval (thetaG F) (r₁ * s₂) * lamG₁ F := by
      rw [map_mul]
      calc Polynomial.aeval (thetaG F) s₁ * Polynomial.aeval (thetaG F) s₂
            * (Polynomial.aeval (thetaG F) r₁ / Polynomial.aeval (thetaG F) s₁
              * lamG₁ F)
          = Polynomial.aeval (thetaG F) s₂
              * (Polynomial.aeval (thetaG F) s₁
                * (Polynomial.aeval (thetaG F) r₁ / Polynomial.aeval (thetaG F) s₁))
              * lamG₁ F := by ring
        _ = Polynomial.aeval (thetaG F) s₂ * Polynomial.aeval (thetaG F) r₁
              * lamG₁ F := by
              rw [mul_div_cancel₀ _ hs₁θ]
        _ = Polynomial.aeval (thetaG F) r₁ * Polynomial.aeval (thetaG F) s₂
              * lamG₁ F := by
              ring
    have e2 : (Polynomial.aeval (thetaG F) s₁ * Polynomial.aeval (thetaG F) s₂)
          * (Polynomial.aeval (thetaG F) r₂ / Polynomial.aeval (thetaG F) s₂
            * lamG₂ F)
        = Polynomial.aeval (thetaG F) (r₂ * s₁) * lamG₂ F := by
      rw [map_mul]
      calc Polynomial.aeval (thetaG F) s₁ * Polynomial.aeval (thetaG F) s₂
            * (Polynomial.aeval (thetaG F) r₂ / Polynomial.aeval (thetaG F) s₂
              * lamG₂ F)
          = Polynomial.aeval (thetaG F) s₁
              * (Polynomial.aeval (thetaG F) s₂
                * (Polynomial.aeval (thetaG F) r₂ / Polynomial.aeval (thetaG F) s₂))
              * lamG₂ F := by ring
        _ = Polynomial.aeval (thetaG F) s₁ * Polynomial.aeval (thetaG F) r₂
              * lamG₂ F := by
              rw [mul_div_cancel₀ _ hs₂θ]
        _ = Polynomial.aeval (thetaG F) r₂ * Polynomial.aeval (thetaG F) s₁
              * lamG₂ F := by
              ring
    rw [e1, e2] at hmul
    exact hmul
  obtain ⟨hA, hB⟩ := carlitzBinary_linearIndependent_G F p f hf hcard
    (r₁ * s₂) (r₂ * s₁) h'
  have hr₁ : r₁ = 0 := by
    rcases mul_eq_zero.mp hA with h | h
    · exact h
    · exact absurd h hs₂
  have hr₂ : r₂ = 0 := by
    rcases mul_eq_zero.mp hB with h | h
    · exact h
    · exact absurd h hs₁
  exact ⟨by rw [hc₁, hr₁]; simp, by rw [hc₂, hr₂]; simp⟩

end OmegaGen
end Positive
end FormalDerivativeSchanuel
