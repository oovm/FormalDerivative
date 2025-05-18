import FormalDerivativeSchanuel.AxStatements
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# 有理常数输入使 Ax–Schanuel 的模常数前提失效

Ax–Schanuel 的前提要求 `x : Fin n → K` 在 `K / C` 中 `ℚ`-线性独立，其中
`C = ker D`。但任何导子都杀死 `1`，所以只要某个 `x i = 1`，该前提就不可能成立：

取 `q = Pi.single i 1`，则 `∑ j, q j • x j = x i = 1 ∈ C`，而 `q ≠ 0`。

因此，微分版 Ax–Schanuel 不能直接处理含有理常数的经典输入，例如
`z = (1, 2πi)`。经典 Schanuel 对这一元组要求 `e` 与 `π` 代数独立；
微分前提在此完全失效，必须另给常数域内部的算术信息。
-/

namespace FormalDerivativeSchanuel

open FormalDerivative

/-- 导子杀死自然数常数。 -/
theorem derivation_map_natCast {K : Type*} [Field K] [CharZero K] {D : K → K}
    (hD : IsDerivation D) (n : ℕ) : D (n : K) = 0 := by
  induction n with
  | zero => simpa using hD.map_zero
  | succ n ih =>
      rw [Nat.cast_succ, hD.map_add, ih, hD.map_one, add_zero]

/-- 导子杀死整数常数。 -/
theorem derivation_map_intCast {K : Type*} [Field K] [CharZero K] {D : K → K}
    (hD : IsDerivation D) (z : ℤ) : D (z : K) = 0 := by
  cases z with
  | ofNat n => simpa using derivation_map_natCast hD n
  | negSucc n =>
      rw [Int.negSucc_eq]
      push_cast
      rw [hD.map_neg, hD.map_add, derivation_map_natCast hD n, hD.map_one,
        zero_add, neg_zero]

/-- 导子杀死有理数常数。 -/
theorem derivation_map_ratCast {K : Type*} [Field K] [CharZero K] {D : K → K}
    (hD : IsDerivation D) (q : ℚ) : D (q : K) = 0 := by
  rw [Rat.cast_def]
  have hq0 : (q.den : K) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hden : D (q.den : K) = 0 := derivation_map_natCast hD q.den
  have hinv : D ((q.den : K)⁻¹) = 0 := by
    have h := hD.map_mul (q.den : K) ((q.den : K)⁻¹)
    rw [mul_inv_cancel₀ hq0, hD.map_one, hden, zero_mul, zero_add] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hq0
  rw [div_eq_mul_inv, hD.map_mul, derivation_map_intCast hD q.num, zero_mul, zero_add,
    hinv, mul_zero]

/-- 若族 `x` 在某个指标上取值为非零有理数 `q`，则它不可能模常数 `ℚ`-线性独立：
取只在该指标为 `q⁻¹` 的系数向量，其和恒为 `1`。 -/
theorem not_modConstantIndependent_of_rat_mem
    {K : Type*} [Field K] [CharZero K] (D : K → K) (hD : IsDerivation D)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → K) (i : ι) {q : ℚ} (hq : q ≠ 0)
    (hi : x i = (q : K)) :
    ¬ (∀ c : ι → ℚ, (∑ j, c j • x j) ∈ constantSubfield D hD → c = 0) := by
  intro hmod
  let c : ι → ℚ := fun j => if j = i then q⁻¹ else 0
  have hc := hmod c ?_
  · have h1 : c i = q⁻¹ := by simp [c]
    rw [hc] at h1
    simp at h1
    exact hq (by simpa using h1.symm)
  · have hqK : (q : K) ≠ 0 := by exact_mod_cast hq
    have hsum' : (∑ j, c j • x j) = q⁻¹ • (q : K) := by
      simp [c, hi]
    have hq1 : q⁻¹ • (q : K) = 1 := by
      simpa [Algebra.smul_def, map_inv₀] using inv_mul_cancel₀ hqK
    rw [hsum', hq1]
    exact mem_constantSubfield.mpr hD.map_one

/-- 若族 `x` 在某个指标上取值为 `1`，则它不可能模常数 `ℚ`-线性独立。 -/
theorem not_modConstantIndependent_of_one_mem
    {K : Type*} [Field K] [CharZero K] (D : K → K) (hD : IsDerivation D)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → K) (i : ι) (hi : x i = 1) :
    ¬ (∀ q : ι → ℚ, (∑ j, q j • x j) ∈ constantSubfield D hD → q = 0) := by
  simpa using not_modConstantIndependent_of_rat_mem D hD x i
    (q := 1) one_ne_zero (by simpa using hi)

/-- 特例：`n = 1`、`x = 1` 时前提失效。 -/
theorem one_modConstantIndependent_false
    {K : Type*} [Field K] [CharZero K] (D : K → K) (hD : IsDerivation D)
    (x : Fin 1 → K) (hx : x 0 = 1) :
    ¬ (∀ q : Fin 1 → ℚ, (∑ i, q i • x i) ∈ constantSubfield D hD → q = 0) :=
  not_modConstantIndependent_of_one_mem D hD x 0 hx

/-- 特例：`(1, 2πi)` 型输入的第一个坐标若为 `1`，前提失效。 -/
theorem period_pair_modConstantIndependent_false
    {K : Type*} [Field K] [CharZero K] (D : K → K) (hD : IsDerivation D)
    (x : Fin 2 → K) (hx0 : x 0 = 1) :
    ¬ (∀ q : Fin 2 → ℚ, (∑ i, q i • x i) ∈ constantSubfield D hD → q = 0) :=
  not_modConstantIndependent_of_one_mem D hD x 0 hx0

/-- 经典输入 `(1, 2πi)` 在 `ℚ` 上线性独立：这是 Schanuel 前提成立、而微分前提
失效的对照实例。 -/
theorem linearIndependent_one_two_pi_I :
    LinearIndependent ℚ ![1, (2 * Real.pi * Complex.I : ℂ)] := by
  rw [linearIndependent_fin2]
  constructor
  · apply mul_ne_zero
    · apply mul_ne_zero
      · norm_num
      · exact_mod_cast Real.pi_ne_zero
    · exact Complex.I_ne_zero
  · intro a h
    have him := congrArg Complex.im h
    simp at him
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have ha : (a : ℝ) = 0 := (mul_eq_zero.mp (by simpa using him)).resolve_right hpi
    have haC : (a : ℂ) = 0 := by exact_mod_cast ha
    have h0 : (0 : ℂ) = 1 := by
      simp [Algebra.smul_def, haC] at h
    norm_num at h0

end FormalDerivativeSchanuel
