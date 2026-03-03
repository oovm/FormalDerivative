import FormalDerivativeRiemann.StepanovGeneral
import Mathlib.Analysis.Complex.Norm

set_option maxHeartbeats 2000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 三次 Stepanov 路线（`m = 3`）：四分类与根计数归约

对 `3h = q − 1`（`q = #F`）与 `F` 中的本原三次单位根 `ζ`（`ζ² + ζ + 1 = 0`、
`ζ ≠ 1`），把三次剩余特征

`χ_ζ(a) = [a^h = 1] + ω·[a^h = ζ] + ω²·[a^h = ζ²]`

（`a = 0` 时三项全灭，故 `χ_ζ(0) = 0`）的特征和化为三个根计数：

* `sum_cubicChar_eq_rootCount`：
  `Σ_x χ_ζ(f(x)) = N(f^h − 1) + ω·N(f^h − ζ) + ω²·N(f^h − ζ²)`；
* `cubic_rootCount_partition`（四分类，含 `f(x) = 0`）：
  `N(f^h − 1) + N(f^h − ζ) + N(f^h − ζ²) + N(f) = q`；
* `abs_cubic_sum_le`（纯算术）：若三类计数都 `≤ (q − N(f))/3 + K`，则
  `‖Σ_x χ_ζ(f(x))‖ ≤ 3K`，其中用到 `1 + ω + ω² = 0` 与 `‖ω‖ = 1`。

于是三次情形下的 Stepanov 任务被精确归结为对 `f^h − τ`（`τ ∈ {1, ζ, ζ²}`）
的根数估计——与二次情形 `StepanovGeneral` 的三分类归约平行。本文件不证明
该根数估计，也不断言任何 L 函数的 RH。
-/

namespace FormalDerivativeRiemann

open Finset Polynomial
open scoped BigOperators

/-! ## 复本原三次单位根 -/

/-- 复本原三次单位根 `ω = (-1 + i√3)/2`。 -/
noncomputable def omega3 : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

@[simp] theorem omega3_re : omega3.re = -1 / 2 := rfl

@[simp] theorem omega3_im : omega3.im = Real.sqrt 3 / 2 := rfl

theorem sqrt3_mul_self : Real.sqrt 3 * Real.sqrt 3 = 3 :=
  Real.mul_self_sqrt (by norm_num)

/-- `ω² + ω + 1 = 0`。 -/
theorem omega3_sq_add : omega3 ^ 2 + omega3 + 1 = 0 := by
  apply Complex.ext
  · simp [omega3, pow_two, Complex.mul_re]
    nlinarith [sqrt3_mul_self]
  · simp [omega3, pow_two, Complex.mul_im]
    ring

/-- `ω ≠ 1`。 -/
theorem omega3_ne_one : omega3 ≠ 1 := by
  intro h
  have him := congrArg Complex.im h
  simp [omega3] at him

/-- `‖ω‖ = 1`。 -/
theorem norm_omega3 : ‖omega3‖ = 1 := by
  have h2 : ‖omega3‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [omega3]
    nlinarith [sqrt3_mul_self]
  nlinarith [norm_nonneg omega3]

/-! ## 域内三次单位根 -/

section Field

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- 三次单位根的三分法：`y ^ 3 = 1` 时 `y ∈ {1, ζ, ζ²}`。 -/
theorem cube_root_trichotomy {ζ y : F} (hζ : ζ ^ 2 + ζ + 1 = 0) (hy : y ^ 3 = 1) :
    y = 1 ∨ y = ζ ∨ y = ζ ^ 2 := by
  have hfac : (y - 1) * (y ^ 2 + y + 1) = 0 := by
    have h : (y - 1) * (y ^ 2 + y + 1) = y ^ 3 - 1 := by ring
    rw [h, hy, sub_self]
  rcases mul_eq_zero.mp hfac with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · have hz : (y - ζ) * (y + ζ + 1) = 0 := by
      have e : (y - ζ) * (y + ζ + 1) = (y ^ 2 + y + 1) - (ζ ^ 2 + ζ + 1) := by ring
      rw [e, h, hζ, sub_zero]
    rcases mul_eq_zero.mp hz with h1 | h1
    · exact Or.inr (Or.inl (sub_eq_zero.mp h1))
    · refine Or.inr (Or.inr ?_)
      have hy' : y = -ζ - 1 := by linear_combination h1
      rw [hy']
      linear_combination -hζ

/-- `ζ ≠ 0`。 -/
theorem zeta_ne_zero {ζ : F} (hζ : ζ ^ 2 + ζ + 1 = 0) : ζ ≠ 0 := by
  intro h
  rw [h] at hζ
  simp at hζ

/-- `ζ ≠ 1` 时 `ζ² ≠ 1`。 -/
theorem zeta_sq_ne_one {ζ : F} (hζ : ζ ^ 2 + ζ + 1 = 0) (hζ1 : ζ ≠ 1) :
    ζ ^ 2 ≠ 1 := by
  intro h
  have hfac : (ζ - 1) * (ζ + 1) = 0 := by
    have : (ζ - 1) * (ζ + 1) = ζ ^ 2 - 1 := by ring
    rw [this, h, sub_self]
  rcases mul_eq_zero.mp hfac with h' | h'
  · exact hζ1 (sub_eq_zero.mp h')
  · have hz : ζ = -1 := by linear_combination h'
    rw [hz] at hζ
    norm_num at hζ

/-- `ζ ≠ 1` 时 `ζ² ≠ ζ`。 -/
theorem zeta_sq_ne_self {ζ : F} (hζ : ζ ^ 2 + ζ + 1 = 0) (hζ1 : ζ ≠ 1) :
    ζ ^ 2 ≠ ζ := by
  intro h
  have hfac : ζ * (ζ - 1) = 0 := by
    have e : ζ * (ζ - 1) = ζ ^ 2 - ζ := by ring
    rw [e, h, sub_self]
  rcases mul_eq_zero.mp hfac with h0 | h1
  · exact zeta_ne_zero hζ h0
  · exact hζ1 (sub_eq_zero.mp h1)

/-! ## 三次剩余特征与根计数 -/

/-- 由域内本原三次单位根 `ζ` 与复本原三次单位根 `ω` 定义的三次剩余特征。 -/
noncomputable def cubicChar (h : ℕ) (ζ : F) (ω : ℂ) (a : F) : ℂ :=
  (if a ^ h = 1 then (1 : ℂ) else 0)
    + (if a ^ h = ζ then ω else 0)
    + (if a ^ h = ζ ^ 2 then ω ^ 2 else 0)

/-- 指示函数求和：`Σ_x [p x]·c = c·#(p)`。 -/
private theorem sum_ite_const (c : ℂ) (p : F → Prop) [DecidablePred p] :
    (∑ x : F, (if p x then c else 0)) = c * ((Finset.univ.filter p).card : ℂ) := by
  classical
  have hpoint : ∀ x : F, (if p x then c else 0) = c * (if p x then (1 : ℂ) else 0) := by
    intro x
    by_cases hp : p x <;> simp [hp]
  rw [Finset.sum_congr rfl (fun x _ => hpoint x), ← Finset.mul_sum]
  simp

/-- **特征和 = 三个根计数**。 -/
theorem sum_cubicChar_eq_rootCount (h : ℕ) (ζ : F)
    (ω : ℂ) (f : F[X]) :
    (∑ x : F, cubicChar h ζ ω (f.eval x))
      = (rootCount F (f ^ h - C (1 : F)) : ℂ)
        + ω * (rootCount F (f ^ h - C ζ) : ℂ)
        + ω ^ 2 * (rootCount F (f ^ h - C (ζ ^ 2)) : ℂ) := by
  classical
  have hfil1 : (Finset.univ.filter (fun x : F => (f.eval x) ^ h = 1))
      = (Finset.univ.filter (fun x : F => (f ^ h - C (1 : F)).eval x = 0)) := by
    apply Finset.filter_congr
    intro x _
    simp [eval_sub, eval_pow, sub_eq_zero]
  have hfil2 : (Finset.univ.filter (fun x : F => (f.eval x) ^ h = ζ))
      = (Finset.univ.filter (fun x : F => (f ^ h - C ζ).eval x = 0)) := by
    apply Finset.filter_congr
    intro x _
    simp [eval_sub, eval_pow, sub_eq_zero]
  have hfil3 : (Finset.univ.filter (fun x : F => (f.eval x) ^ h = ζ ^ 2))
      = (Finset.univ.filter (fun x : F => (f ^ h - C (ζ ^ 2)).eval x = 0)) := by
    apply Finset.filter_congr
    intro x _
    simp [eval_sub, eval_pow, sub_eq_zero]
  calc (∑ x : F, cubicChar h ζ ω (f.eval x))
      = (∑ x : F, (if (f.eval x) ^ h = 1 then (1 : ℂ) else 0))
          + (∑ x : F, (if (f.eval x) ^ h = ζ then ω else 0))
          + (∑ x : F, (if (f.eval x) ^ h = ζ ^ 2 then ω ^ 2 else 0)) := by
        simp only [cubicChar, Finset.sum_add_distrib]
    _ = ((Finset.univ.filter (fun x : F => (f.eval x) ^ h = 1)).card : ℂ)
          + ω * ((Finset.univ.filter (fun x : F => (f.eval x) ^ h = ζ)).card : ℂ)
          + ω ^ 2 * ((Finset.univ.filter (fun x : F => (f.eval x) ^ h = ζ ^ 2)).card : ℂ) := by
        rw [sum_ite_const (1 : ℂ) (fun x : F => (f.eval x) ^ h = 1),
          sum_ite_const ω (fun x : F => (f.eval x) ^ h = ζ),
          sum_ite_const (ω ^ 2) (fun x : F => (f.eval x) ^ h = ζ ^ 2)]
        simp
    _ = (rootCount F (f ^ h - C (1 : F)) : ℂ)
          + ω * (rootCount F (f ^ h - C ζ) : ℂ)
          + ω ^ 2 * (rootCount F (f ^ h - C (ζ ^ 2)) : ℂ) := by
        rw [hfil1, hfil2, hfil3]
        simp [rootCount]

/-- 逐点四分类：`f(x) = 0`、`f(x)^h = 1`、`= ζ`、`= ζ²` 恰有一个成立。 -/
private theorem cubic_four_partition_point
    (h : ℕ) (hh : 0 < h) (h3h : 3 * h = Fintype.card F - 1)
    {ζ : F} (hζ : ζ ^ 2 + ζ + 1 = 0) (hζ1 : ζ ≠ 1) (f : F[X]) (x : F) :
    (if (f ^ h - C (1 : F)).eval x = 0 then (1 : ℕ) else 0)
      + (if (f ^ h - C ζ).eval x = 0 then (1 : ℕ) else 0)
      + (if (f ^ h - C (ζ ^ 2)).eval x = 0 then (1 : ℕ) else 0)
      + (if f.eval x = 0 then (1 : ℕ) else 0) = 1 := by
  classical
  set a := f.eval x with ha
  have hz0 : ζ ≠ 0 := zeta_ne_zero hζ
  have hz0' : ζ ^ 2 ≠ 0 := pow_ne_zero 2 hz0
  have hz1 : ζ ^ 2 ≠ 1 := zeta_sq_ne_one hζ hζ1
  have hz2 : ζ ^ 2 ≠ ζ := zeta_sq_ne_self hζ hζ1
  have hcond : ∀ c : F, ((f ^ h - C c).eval x = 0) ↔ a ^ h = c := by
    intro c
    rw [ha]
    simp [eval_sub, eval_pow, sub_eq_zero]
  have h1ζ : (1 : F) ≠ ζ := fun hh' => hζ1 hh'.symm
  have h1ζ2 : (1 : F) ≠ ζ ^ 2 := fun hh' => hz1 hh'.symm
  have hζζ2 : ζ ≠ ζ ^ 2 := fun hh' => hz2 hh'.symm
  have h0ζ : (0 : F) ≠ ζ := fun hh' => hz0 hh'.symm
  have h0ζ2 : (0 : F) ≠ ζ ^ 2 := fun hh' => hz0' hh'.symm
  simp only [hcond]
  by_cases hfx : a = 0
  · have h0 : a ^ h = 0 := by rw [hfx]; exact zero_pow hh.ne'
    rw [h0, hfx]
    simp [h0ζ, h0ζ2]
  · have hp : (a ^ h) ^ 3 = 1 := by
      rw [← pow_mul, show h * 3 = 3 * h by omega, h3h,
        FiniteField.pow_card_sub_one_eq_one a hfx]
    rcases cube_root_trichotomy hζ hp with h1 | h1 | h1
    · rw [h1]
      simp [h1ζ, h1ζ2, hfx]
    · rw [h1]
      simp [hζ1, hζζ2, hfx]
    · rw [h1]
      simp [hz1, hz2, hfx]

/-- **四分类根计数**：三类根计数加上 `f` 自身的根计数等于 `q`。 -/
theorem cubic_rootCount_partition
    (h : ℕ) (hh : 0 < h) (h3h : 3 * h = Fintype.card F - 1)
    {ζ : F} (hζ : ζ ^ 2 + ζ + 1 = 0) (hζ1 : ζ ≠ 1) (f : F[X]) :
    rootCount F (f ^ h - C (1 : F)) + rootCount F (f ^ h - C ζ)
      + rootCount F (f ^ h - C (ζ ^ 2)) + rootCount F f = Fintype.card F := by
  classical
  have h := Finset.sum_congr rfl (fun x (_ : x ∈ Finset.univ) =>
    cubic_four_partition_point (F := F) h hh h3h hζ hζ1 f x)
  simp only [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one] at h
  simpa [rootCount] using h

/-! ## 纯算术：三类计数接近平均值蕴含特征和界 -/

/-- 若 `A, B, C ≤ (q − r)/3 + K` 且 `A + B + C + r = q`，则
`‖A + ωB + ω²C‖ ≤ 3K`（`ω² + ω + 1 = 0`、`‖ω‖ = 1`）。 -/
theorem abs_cubic_sum_le {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) (hω1 : ‖ω‖ = 1)
    {A B C r q : ℕ} {K : ℝ} (hpart : A + B + C + r = q)
    (hA : (A : ℝ) ≤ ((q : ℝ) - (r : ℝ)) / 3 + K)
    (hB : (B : ℝ) ≤ ((q : ℝ) - (r : ℝ)) / 3 + K)
    (hC : (C : ℝ) ≤ ((q : ℝ) - (r : ℝ)) / 3 + K) :
    ‖(A : ℂ) + ω * (B : ℂ) + ω ^ 2 * (C : ℂ)‖ ≤ 3 * K := by
  have hpartR : (A : ℝ) + (B : ℝ) + (C : ℝ) + (r : ℝ) = (q : ℝ) := by
    exact_mod_cast hpart
  set M : ℝ := ((q : ℝ) - (r : ℝ)) / 3 with hM
  have h3M : 3 * M = (q : ℝ) - (r : ℝ) := by rw [hM]; ring
  have hα : 0 ≤ K - ((A : ℝ) - M) := by linarith
  have hβ : 0 ≤ K - ((B : ℝ) - M) := by linarith
  have hγ : 0 ≤ K - ((C : ℝ) - M) := by linarith
  have hsum0 : ((A : ℝ) - M) + ((B : ℝ) - M) + ((C : ℝ) - M) = 0 := by linarith
  have hkey : (A : ℂ) + ω * (B : ℂ) + ω ^ 2 * (C : ℂ)
      = -((((K - ((A : ℝ) - M)) : ℝ) : ℂ)
          + ω * (((K - ((B : ℝ) - M)) : ℝ) : ℂ)
          + ω ^ 2 * (((K - ((C : ℝ) - M)) : ℝ) : ℂ)) := by
    have hω2 : ω ^ 2 = -1 - ω := by linear_combination hω
    rw [hω2]
    push_cast
    ring
  calc ‖(A : ℂ) + ω * (B : ℂ) + ω ^ 2 * (C : ℂ)‖
      = ‖(((K - ((A : ℝ) - M)) : ℝ) : ℂ)
          + ω * (((K - ((B : ℝ) - M)) : ℝ) : ℂ)
          + ω ^ 2 * (((K - ((C : ℝ) - M)) : ℝ) : ℂ)‖ := by rw [hkey, norm_neg]
    _ ≤ ‖(((K - ((A : ℝ) - M)) : ℝ) : ℂ)
          + ω * (((K - ((B : ℝ) - M)) : ℝ) : ℂ)‖
          + ‖ω ^ 2 * (((K - ((C : ℝ) - M)) : ℝ) : ℂ)‖ := norm_add_le _ _
    _ ≤ (‖(((K - ((A : ℝ) - M)) : ℝ) : ℂ)‖
          + ‖ω * (((K - ((B : ℝ) - M)) : ℝ) : ℂ)‖)
          + ‖ω ^ 2 * (((K - ((C : ℝ) - M)) : ℝ) : ℂ)‖ := by
        have h := norm_add_le ((((K - ((A : ℝ) - M)) : ℝ) : ℂ))
          (ω * (((K - ((B : ℝ) - M)) : ℝ) : ℂ))
        linarith
    _ = (K - ((A : ℝ) - M)) + (K - ((B : ℝ) - M)) + (K - ((C : ℝ) - M)) := by
        rw [norm_mul, norm_mul, norm_pow, hω1, Complex.norm_real, Complex.norm_real,
          Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg hα, abs_of_nonneg hβ, abs_of_nonneg hγ]
        ring
    _ = 3 * K := by linarith

/-! ## 三次 Stepanov 归约 -/

/-- **三次 Stepanov 归约**：三个根计数都接近 `(q − N(f))/3` 时，
三次特征和满足平方根界。 -/
theorem abs_cubicChar_sum_le_of_rootCount
    (h : ℕ) (hh : 0 < h) (h3h : 3 * h = Fintype.card F - 1)
    {ζ : F} (hζ : ζ ^ 2 + ζ + 1 = 0) (hζ1 : ζ ≠ 1) (f : F[X]) {C₀ : ℝ}
    (h1 : (rootCount F (f ^ h - C (1 : F)) : ℝ)
      ≤ ((Fintype.card F : ℝ) - (rootCount F f : ℝ)) / 3
        + C₀ * Real.sqrt (Fintype.card F : ℝ))
    (h2 : (rootCount F (f ^ h - C ζ) : ℝ)
      ≤ ((Fintype.card F : ℝ) - (rootCount F f : ℝ)) / 3
        + C₀ * Real.sqrt (Fintype.card F : ℝ))
    (h3 : (rootCount F (f ^ h - C (ζ ^ 2)) : ℝ)
      ≤ ((Fintype.card F : ℝ) - (rootCount F f : ℝ)) / 3
        + C₀ * Real.sqrt (Fintype.card F : ℝ)) :
    ‖∑ x : F, cubicChar h ζ omega3 (f.eval x)‖
      ≤ 3 * C₀ * Real.sqrt (Fintype.card F : ℝ) := by
  classical
  rw [sum_cubicChar_eq_rootCount (F := F) h ζ omega3 f]
  have hpart := cubic_rootCount_partition (F := F) h hh h3h hζ hζ1 f
  have hmain := abs_cubic_sum_le (ω := omega3) omega3_sq_add norm_omega3
    (A := rootCount F (f ^ h - C (1 : F)))
    (B := rootCount F (f ^ h - C ζ))
    (C := rootCount F (f ^ h - C (ζ ^ 2)))
    (r := rootCount F f) (q := Fintype.card F)
    (K := C₀ * Real.sqrt (Fintype.card F : ℝ)) hpart h1 h2 h3
  simpa only [mul_assoc] using hmain

end Field

end FormalDerivativeRiemann
