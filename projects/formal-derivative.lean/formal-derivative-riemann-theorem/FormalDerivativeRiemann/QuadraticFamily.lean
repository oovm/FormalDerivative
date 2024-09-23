import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# 整族二次特征的结构层：Hasse 界、根模长与临界线

本文件把 [10 计划](../../../../规划设计/formal-derivative/10-RH从有限域二次特征起步.md)
中“从单例走到整族二次特征”的部分写成不依赖具体模的多项式结论。

对奇数 `q` 上的平方自由三次模，目标 L 多项式形如

`L(u) = 1 - a u + q u^2`。

临界线要求 `|a| ≤ 2√q`。本文件不假设该界，而是把它拆成三件可检查的事：

* `frobeniusDegreeForm`：Frobenius 次数形式 `q x² - a x y + y²`。它在全平面非负
  当且仅当 `a² ≤ 4q`（`frobeniusDegreeForm_nonneg_iff`），这正是“Frobenius 减去
  `λ` 的次数非负”的代数内容。
* `familyL_root_normSq`：判别式非正时，`1 - a u + q u²` 的每个复根满足
  `‖u‖² = q⁻¹`（`root_normSq_of_disc_nonpos`）。
* `familyL_critical_line`：若 `u = q^{-s}` 是根且 `a² ≤ 4q`，则 `Re s = 1/2`。

几何输入（把 `a` 识别为椭圆曲线 `y² = M(x)` 的 Frobenius 迹）不在本文件；本文件
只把它化为 `frobeniusDegreeForm` 的非负性，便于将来换成数域侧的行列式上下界。
-/

namespace FormalDerivativeRiemann

/-- 整族 L 多项式：`1 - a u + q u²`，其中 `a, q` 为实数。 -/
noncomputable def familyL (q a : ℝ) (u : ℂ) : ℂ :=
  1 - (a : ℂ) * u + (q : ℂ) * u ^ 2

/-- 判别式非正时，二次方程的复根满足 `‖u‖² = c`。 -/
theorem root_normSq_of_disc_nonpos {b c : ℝ} (hc : 0 < c) (hb : b ^ 2 ≤ 4 * c)
    {u : ℂ} (hu : u ^ 2 - (b : ℂ) * u + (c : ℂ) = 0) : ‖u‖ ^ 2 = c := by
  have hconj : (starRingEnd ℂ) u ^ 2 - (b : ℂ) * (starRingEnd ℂ) u + (c : ℂ) = 0 := by
    have h := congrArg (starRingEnd ℂ) hu
    simpa using h
  have hfac : (u - (starRingEnd ℂ) u) * (u + (starRingEnd ℂ) u - (b : ℂ)) = 0 := by
    have h : (u - (starRingEnd ℂ) u) * (u + (starRingEnd ℂ) u - (b : ℂ)) =
        (u ^ 2 - (b : ℂ) * u + (c : ℂ)) -
          ((starRingEnd ℂ) u ^ 2 - (b : ℂ) * (starRingEnd ℂ) u + (c : ℂ)) := by
      ring
    rw [h, hu, hconj, sub_zero]
  rcases mul_eq_zero.mp hfac with hreal | hsum
  · -- 根为实数：判别式非正迫使它是重根
    have hconj_eq : u = (starRingEnd ℂ) u := sub_eq_zero.mp hreal
    have him : u.im = 0 := by
      have h2 := congrArg Complex.im hconj_eq
      simp at h2
      linarith
    have hre : u = (u.re : ℂ) := by
      apply Complex.ext
      · simp
      · simp [him]
    have ht : (u.re : ℝ) ^ 2 - b * u.re + c = 0 := by
      have h := hu
      rw [hre] at h
      exact_mod_cast h
    have hdisc : b ^ 2 - 4 * c = 0 := by
      nlinarith [sq_nonneg (u.re - b / 2), ht]
    have ht2 : u.re = b / 2 := by
      nlinarith [sq_nonneg (u.re - b / 2), ht]
    have hcval : c = (b / 2) ^ 2 := by nlinarith
    rw [hre, ht2, Complex.norm_real, Real.norm_eq_abs, sq_abs, hcval]
  · -- 根与其共轭成对：乘积为 `c`
    have hsum' : u + (starRingEnd ℂ) u = (b : ℂ) := sub_eq_zero.mp hsum
    have hprod : u * (starRingEnd ℂ) u = (c : ℂ) := by
      calc u * (starRingEnd ℂ) u = u * ((b : ℂ) - u) := by rw [← hsum']; ring
        _ = (b : ℂ) * u - u ^ 2 := by ring
        _ = (c : ℂ) := by linear_combination -hu
    have hnormSq : Complex.normSq u = c := by
      have hre : (u * (starRingEnd ℂ) u).re = u.re * u.re + u.im * u.im := by
        simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      calc Complex.normSq u = (u * (starRingEnd ℂ) u).re := by
            rw [Complex.normSq_apply, hre]
        _ = c := by rw [hprod]; simp
    rwa [← Complex.normSq_eq_norm_sq]

/-- `1 - a u + q u²` 的根满足 `‖u‖² = q⁻¹`，只要 `a² ≤ 4q` 且 `q > 0`。 -/
theorem familyL_root_normSq {q a : ℝ} (hq : 0 < q) (ha : a ^ 2 ≤ 4 * q)
    {u : ℂ} (hu : familyL q a u = 0) : ‖u‖ ^ 2 = (q : ℝ)⁻¹ := by
  have hqne : (q : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hq
  have hb : (a / q : ℝ) ^ 2 ≤ 4 * (q⁻¹ : ℝ) := by
    have hq2 : (0 : ℝ) < q ^ 2 := by positivity
    rw [div_pow, div_le_iff₀ hq2]
    field_simp
    linarith
  apply root_normSq_of_disc_nonpos (inv_pos.mpr hq) hb
  have h : (q : ℂ) * (u ^ 2 - ((a / q : ℝ) : ℂ) * u + ((q⁻¹ : ℝ) : ℂ)) =
      1 - (a : ℂ) * u + (q : ℂ) * u ^ 2 := by
    push_cast
    field_simp
    ring
  have h0 : (q : ℂ) * (u ^ 2 - ((a / q : ℝ) : ℂ) * u + ((q⁻¹ : ℝ) : ℂ)) = 0 := by
    rw [h]
    simpa [familyL] using hu
  exact (mul_eq_zero.mp h0).resolve_left hqne

/-- Frobenius 次数形式 `q x² - a x y + y²`。 -/
def frobeniusDegreeForm (q a : ℝ) (x y : ℝ) : ℝ :=
  q * x ^ 2 - a * x * y + y ^ 2

/-- 次数形式在全平面非负，当且仅当 Hasse 界 `a² ≤ 4q` 成立。 -/
theorem frobeniusDegreeForm_nonneg_iff {q a : ℝ} (hq : 0 < q) :
    (∀ x y : ℝ, 0 ≤ frobeniusDegreeForm q a x y) ↔ a ^ 2 ≤ 4 * q := by
  constructor
  · intro h
    have h1 := h a (2 * q)
    have h2 : frobeniusDegreeForm q a a (2 * q) = q * (4 * q - a ^ 2) := by
      unfold frobeniusDegreeForm
      ring
    rw [h2] at h1
    nlinarith
  · intro h x y
    have hqne : q ≠ 0 := ne_of_gt hq
    have hform : frobeniusDegreeForm q a x y =
        q * (x - (a / (2 * q)) * y) ^ 2 + (1 - a ^ 2 / (4 * q)) * y ^ 2 := by
      unfold frobeniusDegreeForm
      field_simp
      ring
    rw [hform]
    have hcoef : 0 ≤ 1 - a ^ 2 / (4 * q) := by
      rw [sub_nonneg, div_le_one (by positivity : (0 : ℝ) < 4 * q)]
      linarith
    have h1 : 0 ≤ q * (x - (a / (2 * q)) * y) ^ 2 :=
      mul_nonneg hq.le (sq_nonneg _)
    have h2 : 0 ≤ (1 - a ^ 2 / (4 * q)) * y ^ 2 :=
      mul_nonneg hcoef (sq_nonneg _)
    linarith

/-- 由次数形式非负推出 Hasse 界。 -/
theorem hasse_of_degree_nonneg {q a : ℝ} (hq : 0 < q)
    (h : ∀ x y : ℝ, 0 ≤ frobeniusDegreeForm q a x y) : a ^ 2 ≤ 4 * q :=
  (frobeniusDegreeForm_nonneg_iff hq).mp h

/-- 由 Hasse 界推出次数形式非负。 -/
theorem degree_nonneg_of_hasse {q a : ℝ} (hq : 0 < q) (h : a ^ 2 ≤ 4 * q) :
    ∀ x y : ℝ, 0 ≤ frobeniusDegreeForm q a x y :=
  (frobeniusDegreeForm_nonneg_iff hq).mpr h

/-- 几何事实中的次数形式：`deg([m] - [n]π) = m² - a m n + q n²`。 -/
def frobeniusDegreeFormMN (q a m n : ℝ) : ℝ :=
  m ^ 2 - a * m * n + q * n ^ 2

/-- 两种写法只差交换变量。 -/
theorem frobeniusDegreeFormMN_eq (q a m n : ℝ) :
    frobeniusDegreeFormMN q a m n = frobeniusDegreeForm q a n m := by
  unfold frobeniusDegreeFormMN frobeniusDegreeForm
  ring

/-- `m² - a m n + q n²` 全平面非负，当且仅当 `a² ≤ 4q`。 -/
theorem frobeniusDegreeFormMN_nonneg_iff {q a : ℝ} (hq : 0 < q) :
    (∀ m n : ℝ, 0 ≤ frobeniusDegreeFormMN q a m n) ↔ a ^ 2 ≤ 4 * q := by
  rw [← frobeniusDegreeForm_nonneg_iff hq]
  constructor
  · intro h x y
    have := h y x
    rwa [frobeniusDegreeFormMN_eq] at this
  · intro h m n
    rw [frobeniusDegreeFormMN_eq]
    exact h n m

/-- 由几何事实 `deg([m] - [n]π) = m² - a m n + q n² ≥ 0` 推出 Hasse 界。
几何输入只剩“`a` 是 Frobenius 迹”这一识别。 -/
theorem hasse_of_frobenius_degree {q a : ℝ} (hq : 0 < q)
    (h : ∀ m n : ℝ, 0 ≤ frobeniusDegreeFormMN q a m n) : a ^ 2 ≤ 4 * q :=
  (frobeniusDegreeFormMN_nonneg_iff hq).mp h

/-- 符号对齐：`L = 1 - a u + q u²` 的一次项系数是 `-a`。 -/
theorem familyL_reading (q a : ℝ) (u : ℂ) :
    familyL q a u = 1 + ((-a : ℝ) : ℂ) * u + (q : ℂ) * u ^ 2 := by
  unfold familyL
  push_cast
  ring

/-- Hasse 界写成通常的 `|a| ≤ 2√q`。 -/
theorem abs_le_two_sqrt {q a : ℝ} (hq : 0 ≤ q) (h : a ^ 2 ≤ 4 * q) :
    |a| ≤ 2 * Real.sqrt q := by
  have hsqrt : (Real.sqrt q) ^ 2 = q := Real.sq_sqrt hq
  have hnn : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
  rw [abs_le]
  constructor <;> nlinarith

/-- 实系数二次多项式的复根对共轭封闭。 -/
theorem familyL_root_conj {q a : ℝ} {u : ℂ} (hu : familyL q a u = 0) :
    familyL q a (starRingEnd ℂ u) = 0 := by
  unfold familyL at *
  have h := congrArg (starRingEnd ℂ) hu
  simpa using h

/-- 局部函数方程：`L(u) = q u² L(1/(q u))`。 -/
theorem familyL_functional {q a : ℝ} (hq : (q : ℂ) ≠ 0) {u : ℂ} (hu : u ≠ 0) :
    (q : ℂ) * u ^ 2 * familyL q a (1 / ((q : ℂ) * u)) = familyL q a u := by
  unfold familyL
  field_simp
  ring

/-- 根在 `u ↦ 1/(q u)` 下封闭。 -/
theorem familyL_root_reciprocal {q a : ℝ} (hq : (q : ℂ) ≠ 0) {u : ℂ} (hu : u ≠ 0)
    (h : familyL q a u = 0) : familyL q a (1 / ((q : ℂ) * u)) = 0 := by
  have hf := familyL_functional (a := a) hq hu
  rw [h] at hf
  have hne : (q : ℂ) * u ^ 2 ≠ 0 := mul_ne_zero hq (pow_ne_zero 2 hu)
  exact (mul_eq_zero.mp hf).resolve_left hne

/-- 整族临界线：`1 - a u + q u²` 的根 `u = q^{-s}` 满足 `Re s = 1/2`。 -/
theorem familyL_critical_line {q a : ℝ} (hq : 1 < q) (ha : a ^ 2 ≤ 4 * q)
    {u s : ℂ} (hu : familyL q a u = 0) (hs : u = (q : ℂ) ^ (-s)) : s.re = 1 / 2 := by
  have hq0 : 0 < q := by linarith
  have hq1 : (q : ℝ) ≠ 1 := ne_of_gt hq
  have hnorm2 : ‖u‖ ^ 2 = (q : ℝ)⁻¹ := familyL_root_normSq hq0 ha hu
  have hsq : ((q : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (q : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hq0)]
    norm_num
    rw [Real.rpow_neg_one]
  have hnorm : ‖u‖ = (q : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have h2 : ‖u‖ ^ 2 = ((q : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 := by
      rw [hnorm2, hsq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with h | h
    · exact h
    · have hnn : 0 ≤ (q : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hq0.le _
      have hnorm_nonneg : 0 ≤ ‖u‖ := norm_nonneg u
      nlinarith
  have hexp : ‖(q : ℂ) ^ (-s)‖ = (q : ℝ) ^ (-s.re) :=
    Complex.norm_cpow_eq_rpow_re_of_pos hq0 (-s)
  have hkey : (q : ℝ) ^ (-s.re) = (q : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [← hexp, ← hs, hnorm]
  have hExp := (Real.rpow_right_inj hq0 hq1).mp hkey
  linarith

end FormalDerivativeRiemann
