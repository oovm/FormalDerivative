import FormalDerivativeRiemann.StepanovCubicGeneral
import Mathlib.Algebra.CharP.Lemmas

set_option maxHeartbeats 2000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# `y³ = D(x)` 的 Bombieri 基础模型（逻辑块 S8b-1）

曲线 `y³ = D(x)`（`deg D = 4`）上的仿射函数记作

`u = A(x) + y·B(x) + y²·C(x)`，

其到 `F(x)` 的范数为

`normPoly u = A³ + D·B³ + D²·C³ − 3·D·A·B·C`。

本文件建立 Bombieri–Stepanov 论证的代数基础（与 `BombieriStepanov` 的
`y² = f(x)` 模型平行）：

* `cube_prod_identity`：三次单位根乘积恒等式
  `(x+y+z)(x+ωy+ω²z)(x+ω²y+ωz) = x³+y³+z³−3xyz`；
* `eval_normPoly_eq_prod`：在曲线点 `(x,y)`（`y³ = D(x)`）处，
  `normPoly u` 的读数等于三个共轭读数的乘积；
* `eval_normPoly_eq_zero`：`u` 在曲线点消失 ⇒ 范数在该 `x` 处消失；
* 次数预算：`normPoly` 的次数 `≤ max (3·deg A) (4+3·deg B) (8+3·deg C)`，
  三项的次数模 `3` 分别余 `0,1,2`，故不相互抵消；
* `normPoly_eq_zero_iff`：`normPoly u = 0 ↔ u = 0`（`deg D = 4`、`3 ≠ 0`）；
* `fiberZeros_card_le_three`：固定 `x` 上至多 `3` 个曲线点。

这些是把"辅助函数在曲线有理点上的消失"转成次数预算的代数输入；本文件
不包含 Bombieri 的 Frobenius 构造与点数上界。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {F : Type*} [Field F]

/-! ## 三次单位根的乘积恒等式 -/

/-- **三次单位根乘积恒等式**：`ω² + ω + 1 = 0` 时
`(x+y+z)(x+ωy+ω²z)(x+ω²y+ωz) = x³ + y³ + z³ − 3xyz`。 -/
theorem cube_prod_identity {R : Type*} [CommRing R] (x y z ω : R)
    (hω : ω ^ 2 + ω + 1 = 0) :
    (x + y + z) * (x + ω * y + ω ^ 2 * z) * (x + ω ^ 2 * y + ω * z)
      = x ^ 3 + y ^ 3 + z ^ 3 - 3 * x * y * z := by
  have key : (x + y + z) * (x + ω * y + ω ^ 2 * z) * (x + ω ^ 2 * y + ω * z)
      = (x ^ 3 + y ^ 3 + z ^ 3 - 3 * x * y * z)
        + (ω ^ 2 + ω + 1) * ((x + y + z) *
            (x * y + x * z + y ^ 2 * (ω - 1) + y * z * (ω ^ 2 - ω + 1)
              + z ^ 2 * (ω - 1))) := by
    ring
  rw [key, hω, zero_mul, add_zero]

/-! ## 仿射函数模型与范数 -/

/-- 曲线 `y³ = D(x)` 上的仿射函数 `A(x) + y·B(x) + y²·C(x)`。 -/
structure CFunc3 (D : F[X]) where
  A : F[X]
  B : F[X]
  C : F[X]

namespace CFunc3

variable {D : F[X]}

/-- 求值 `(A + yB + y²C)(x,y) = A(x) + y·B(x) + y²·C(x)`。 -/
noncomputable def eval (u : CFunc3 D) (x y : F) : F :=
  u.A.eval x + y * u.B.eval x + y ^ 2 * u.C.eval x

/-- 范数 `A³ + D·B³ + D²·C³ − 3·D·A·B·C`。 -/
noncomputable def normPoly (u : CFunc3 D) : F[X] :=
  u.A ^ 3 + D * u.B ^ 3 + D ^ 2 * u.C ^ 3 - 3 * D * u.A * u.B * u.C

/-- 无穷远极点阶（由范数次数读出）。 -/
noncomputable def poleOrder (u : CFunc3 D) : ℕ := (normPoly u).natDegree

/-! ## 求值与共轭乘积 -/

/-- 在曲线点处编号识别：`eval u x (ζ*y) = A + ζ y B + ζ² y² C`。 -/
theorem eval_mul_zeta (u : CFunc3 D) (x y ζ : F) (_hζ : ζ ^ 2 + ζ + 1 = 0) :
    eval u x (ζ * y) = u.A.eval x + ζ * y * u.B.eval x + ζ ^ 2 * y ^ 2 * u.C.eval x := by
  have h1 : (ζ * y) ^ 2 = ζ ^ 2 * y ^ 2 := by ring
  simp only [eval, h1]

/-- **范数的共轭乘积读数**：`y³ = D(x)` 时
`normPoly u` 在 `x` 处的值等于三个共轭点上的读数之积。 -/
theorem eval_normPoly_eq_prod (u : CFunc3 D) {x y ζ : F}
    (hζ : ζ ^ 2 + ζ + 1 = 0) (hy : y ^ 3 = D.eval x) :
    (normPoly u).eval x = eval u x y * eval u x (ζ * y) * eval u x (ζ ^ 2 * y) := by
  have key := cube_prod_identity (x := u.A.eval x) (y := y * u.B.eval x)
    (z := y ^ 2 * u.C.eval x) (ω := ζ) hζ
  have hR : u.A.eval x ^ 3 + (y * u.B.eval x) ^ 3 + (y ^ 2 * u.C.eval x) ^ 3
      - 3 * u.A.eval x * (y * u.B.eval x) * (y ^ 2 * u.C.eval x)
      = u.A.eval x ^ 3 + D.eval x * u.B.eval x ^ 3 + D.eval x ^ 2 * u.C.eval x ^ 3
        - 3 * D.eval x * u.A.eval x * u.B.eval x * u.C.eval x := by
    have e1 : (y * u.B.eval x) ^ 3 = y ^ 3 * u.B.eval x ^ 3 := by ring
    have e2 : (y ^ 2 * u.C.eval x) ^ 3 = (y ^ 3) ^ 2 * u.C.eval x ^ 3 := by ring
    have e3 : 3 * u.A.eval x * (y * u.B.eval x) * (y ^ 2 * u.C.eval x)
        = 3 * (y ^ 3) * u.A.eval x * u.B.eval x * u.C.eval x := by ring
    rw [e1, e2, e3, hy]
  rw [hR] at key
  have hζ3 : ζ ^ 3 = 1 := by
    have h2 : ζ ^ 2 = -1 - ζ := by linear_combination hζ
    calc ζ ^ 3 = ζ * ζ ^ 2 := by ring
      _ = ζ * (-1 - ζ) := by rw [h2]
      _ = -ζ - ζ ^ 2 := by ring
      _ = -ζ - (-1 - ζ) := by rw [h2]
      _ = 1 := by ring
  have hζ4 : ζ ^ 4 = ζ := by rw [pow_succ, hζ3, one_mul]
  simp only [normPoly, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_ofNat]
  rw [← key]
  simp only [eval]
  rw [show (ζ * y) ^ 2 = ζ ^ 2 * y ^ 2 from by ring,
    show (ζ ^ 2 * y) ^ 2 = ζ ^ 4 * y ^ 2 from by ring, hζ4]
  ring

/-- **范数在消失点处为零**：若 `y³ = D(x)` 且 `u(x,y) = 0`，则
`normPoly u` 在 `x` 处取零。 -/
theorem eval_normPoly_eq_zero (u : CFunc3 D) {x y : F}
    (hy : y ^ 3 = D.eval x) (hu : eval u x y = 0) :
    (normPoly u).eval x = 0 := by
  have hA : u.A.eval x = -(y * u.B.eval x + y ^ 2 * u.C.eval x) := by
    simp only [eval] at hu
    linear_combination hu
  have hmain : (normPoly u).eval x
      = (-(y * u.B.eval x + y ^ 2 * u.C.eval x)) ^ 3
        + D.eval x * u.B.eval x ^ 3 + D.eval x ^ 2 * u.C.eval x ^ 3
        - 3 * D.eval x * (-(y * u.B.eval x + y ^ 2 * u.C.eval x))
          * u.B.eval x * u.C.eval x := by
    simp only [normPoly, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_ofNat]
    rw [hA]
  rw [hmain]
  rw [← hy]
  ring

/-! ## 次数预算 -/

/-- `(A³).natDegree = 3·deg A`。 -/
theorem natDegree_cube {A : F[X]} (hA : A ≠ 0) : (A ^ 3).natDegree = 3 * A.natDegree := by
  rw [Polynomial.natDegree_pow'
    (pow_ne_zero 3 (Polynomial.leadingCoeff_ne_zero.mpr hA))]

/-- `(D·B³).natDegree = 4 + 3·deg B`（`deg D = 4`）。 -/
theorem natDegree_D_mul_cube (hD : D.natDegree = 4) {B : F[X]} (hB : B ≠ 0) :
    (D * B ^ 3).natDegree = 4 + 3 * B.natDegree := by
  have hD0 : D ≠ 0 := by rintro rfl; simp at hD
  rw [Polynomial.natDegree_mul hD0 (pow_ne_zero 3 hB), natDegree_cube hB, hD]

/-- `(D²·C³).natDegree = 8 + 3·deg C`（`deg D = 4`）。 -/
theorem natDegree_D_sq_mul_cube (hD : D.natDegree = 4) {C : F[X]} (hC : C ≠ 0) :
    (D ^ 2 * C ^ 3).natDegree = 8 + 3 * C.natDegree := by
  have hD0 : D ≠ 0 := by rintro rfl; simp at hD
  have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hD0
  have hDsq : (D ^ 2).natDegree = 2 * D.natDegree := by
    rw [Polynomial.natDegree_pow'
      (pow_ne_zero 2 (Polynomial.leadingCoeff_ne_zero.mpr hD0))]
  rw [Polynomial.natDegree_mul hD2 (pow_ne_zero 3 hC), hDsq, natDegree_cube hC, hD]

/-- 交叉项次数严格小于三项对角次数的最大值：`4+a+b+c < max (3a) (max (4+3b) (8+3c))`。 -/
theorem cross_degree_lt (a b c : ℕ) :
    4 + a + b + c < max (3 * a) (max (4 + 3 * b) (8 + 3 * c)) := by
  rcases le_total (max (4 + 3 * b) (8 + 3 * c)) (3 * a) with h | h
  · -- `3a` 最大
    have h2 : 4 + 3 * b ≤ 3 * a := le_trans (le_max_left _ _) h
    have h3 : 8 + 3 * c ≤ 3 * a := le_trans (le_max_right _ _) h
    have hb : b ≤ a - 2 := by omega
    have hc : c ≤ a - 3 := by omega
    have : 8 ≤ 3 * a := by omega
    rw [max_eq_left h]
    omega
  · -- `max (4+3b) (8+3c)` 最大
    rw [max_eq_right h]
    rcases le_total (8 + 3 * c) (4 + 3 * b) with hbc | hbc
    · have h2 : 3 * a ≤ 4 + 3 * b := by omega
      have h3 : 8 + 3 * c ≤ 4 + 3 * b := hbc
      have ha : a ≤ b + 1 := by omega
      have hc : c ≤ b - 2 := by omega
      rw [max_eq_left hbc]
      omega
    · have h2 : 3 * a ≤ 8 + 3 * c := by omega
      have h3 : 4 + 3 * b ≤ 8 + 3 * c := hbc
      have ha : a ≤ c + 2 := by omega
      have hb : b ≤ c + 1 := by omega
      rw [max_eq_right hbc]
      omega

/-- 两多项式次数不同 ⇒ 和取较大次数。 -/
theorem natDegree_add_eq_max_of_ne {p q : F[X]} (h : p.natDegree ≠ q.natDegree) :
    (p + q).natDegree = max p.natDegree q.natDegree := by
  rcases lt_or_gt_of_ne h with hlt | hlt
  · rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt, max_eq_right hlt.le]
  · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, max_eq_left hlt.le]

/-- 三项次数两两不同 ⇒ 和取最大次数。 -/
theorem natDegree_add_three_eq_max {p q r : F[X]}
    (hpq : p.natDegree ≠ q.natDegree) (hpr : p.natDegree ≠ r.natDegree)
    (hqr : q.natDegree ≠ r.natDegree) :
    (p + q + r).natDegree = max p.natDegree (max q.natDegree r.natDegree) := by
  have h1 : (p + q).natDegree = max p.natDegree q.natDegree :=
    natDegree_add_eq_max_of_ne hpq
  have h2 : (p + q).natDegree ≠ r.natDegree := by
    rw [h1]
    rcases lt_trichotomy (max p.natDegree q.natDegree) r.natDegree with hlt | heq | hgt
    · exact ne_of_lt hlt
    · intro hmaxeq
      rcases max_cases p.natDegree q.natDegree with ⟨hmax, _⟩ | ⟨hmax, _⟩
      · exact hpr (hmax.symm.trans hmaxeq)
      · exact hqr (hmax.symm.trans hmaxeq)
    · exact ne_of_gt hgt
  rw [show p + q + r = (p + q) + r from rfl, natDegree_add_eq_max_of_ne h2, h1, max_assoc]

/-- **范数次数的上界**：`≤ max (3·deg A) (4+3·deg B) (8+3·deg C)`。 -/
theorem natDegree_normPoly_le (hD : D.natDegree = 4) (u : CFunc3 D) :
    (normPoly u).natDegree ≤
      max (3 * u.A.natDegree) (max (4 + 3 * u.B.natDegree) (8 + 3 * u.C.natDegree)) := by
  have hA3 : (u.A ^ 3).natDegree ≤ 3 * u.A.natDegree :=
    Polynomial.natDegree_pow_le (p := u.A) (n := 3)
  have hDB3 : (D * u.B ^ 3).natDegree ≤ 4 + 3 * u.B.natDegree := by
    calc (D * u.B ^ 3).natDegree ≤ D.natDegree + (u.B ^ 3).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 4 + 3 * u.B.natDegree := by
          have := Polynomial.natDegree_pow_le (p := u.B) (n := 3)
          omega
  have hD2C3 : (D ^ 2 * u.C ^ 3).natDegree ≤ 8 + 3 * u.C.natDegree := by
    calc (D ^ 2 * u.C ^ 3).natDegree ≤ (D ^ 2).natDegree + (u.C ^ 3).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 8 + 3 * u.C.natDegree := by
          have h2 : (D ^ 2).natDegree ≤ 2 * D.natDegree :=
            Polynomial.natDegree_pow_le
          have h3 := Polynomial.natDegree_pow_le (p := u.C) (n := 3)
          omega
  have hcross : (3 * D * u.A * u.B * u.C).natDegree ≤
      max (3 * u.A.natDegree) (max (4 + 3 * u.B.natDegree) (8 + 3 * u.C.natDegree)) := by
    have hdeg : (3 * D * u.A * u.B * u.C).natDegree ≤
        4 + u.A.natDegree + u.B.natDegree + u.C.natDegree := by
      calc (3 * D * u.A * u.B * u.C).natDegree
          ≤ (3 * D * u.A * u.B).natDegree + u.C.natDegree := Polynomial.natDegree_mul_le
        _ ≤ ((3 * D * u.A).natDegree + u.B.natDegree) + u.C.natDegree := by
            have := Polynomial.natDegree_mul_le (p := (3 : F[X]) * D * u.A) (q := u.B)
            omega
        _ ≤ (((3 : F[X]) * D).natDegree + u.A.natDegree) + u.B.natDegree + u.C.natDegree := by
            have := Polynomial.natDegree_mul_le (p := (3 : F[X]) * D) (q := u.A)
            omega
        _ ≤ ((D.natDegree + u.A.natDegree) + u.B.natDegree) + u.C.natDegree := by
            have := Polynomial.natDegree_mul_le (p := (3 : F[X])) (q := D)
            have h3 : ((3 : F[X])).natDegree = 0 := by simp
            omega
        _ = 4 + u.A.natDegree + u.B.natDegree + u.C.natDegree := by rw [hD]
    exact hdeg.trans (le_of_lt (cross_degree_lt _ _ _))
  have hdiag : (u.A ^ 3 + D * u.B ^ 3 + D ^ 2 * u.C ^ 3).natDegree ≤
      max (3 * u.A.natDegree) (max (4 + 3 * u.B.natDegree) (8 + 3 * u.C.natDegree)) := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact ((Polynomial.natDegree_add_le _ _).trans (max_le_max hA3 hDB3)).trans
        (max_le_max (le_refl _) (le_max_left _ _))
    · exact hD2C3.trans ((le_max_right _ _).trans (le_max_right _ _))
  exact (Polynomial.natDegree_sub_le _ _).trans (max_le hdiag hcross)

/-- **极点阶上界**：分量次数满足预算时 `poleOrder u ≤ n`。 -/
theorem poleOrder_le_of_deg_le (hD : D.natDegree = 4) {n : ℕ} {u : CFunc3 D}
    (hA : 3 * u.A.natDegree ≤ n) (hB : 4 + 3 * u.B.natDegree ≤ n)
    (hC : 8 + 3 * u.C.natDegree ≤ n) :
    poleOrder u ≤ n :=
  (natDegree_normPoly_le hD u).trans (max_le hA (max_le hB hC))

/-! ## 范数非零 -/

/-- 交叉项的次数（三个分量都非零、`3 ≠ 0`）。 -/
theorem natDegree_cross (hD : D.natDegree = 4) (h3 : (3 : F) ≠ 0)
    {u : CFunc3 D} (hA : u.A ≠ 0) (hB : u.B ≠ 0) (hC : u.C ≠ 0) :
    (3 * D * u.A * u.B * u.C).natDegree
      = 4 + u.A.natDegree + u.B.natDegree + u.C.natDegree := by
  have hD0 : D ≠ 0 := by rintro rfl; simp at hD
  have h3poly : (3 : F[X]) ≠ 0 := by
    rw [show (3 : F[X]) = Polynomial.C (3 : F) from rfl, Polynomial.C_ne_zero]
    exact h3
  have h3D : (3 : F[X]) * D ≠ 0 := mul_ne_zero h3poly hD0
  have h3DA : (3 : F[X]) * D * u.A ≠ 0 := mul_ne_zero h3D hA
  have h3DAB : (3 : F[X]) * D * u.A * u.B ≠ 0 := mul_ne_zero h3DA hB
  rw [Polynomial.natDegree_mul h3DAB hC, Polynomial.natDegree_mul h3DA hB,
    Polynomial.natDegree_mul h3D hA, Polynomial.natDegree_mul h3poly hD0,
    show ((3 : F[X])).natDegree = 0 from by simp, hD]

/-- 三项和：若非零项的次数两两不同，则和不等于零。 -/
theorem add_three_ne_zero_of_ne {p q r : F[X]}
    (hpq : p ≠ 0 → q ≠ 0 → p.natDegree ≠ q.natDegree)
    (hpr : p ≠ 0 → r ≠ 0 → p.natDegree ≠ r.natDegree)
    (hqr : q ≠ 0 → r ≠ 0 → q.natDegree ≠ r.natDegree)
    (h : p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0) : p + q + r ≠ 0 := by
  intro h0
  rcases eq_or_ne p 0 with hp0 | hp
  · rcases eq_or_ne q 0 with hq0 | hq
    · rw [hp0, hq0, zero_add, zero_add] at h0
      rcases h with h' | h' | h'
      · exact h' hp0
      · exact h' hq0
      · exact h' h0
    · rcases eq_or_ne r 0 with hr0 | hr
      · rw [hp0, hr0, zero_add, add_zero] at h0
        exact hq h0
      · rw [hp0, zero_add] at h0
        have hdeg : q.natDegree = r.natDegree := by
          rw [add_eq_zero_iff_eq_neg.mp h0, Polynomial.natDegree_neg]
        exact hqr hq hr hdeg
  · rcases eq_or_ne q 0 with hq0 | hq
    · rcases eq_or_ne r 0 with hr0 | hr
      · rw [hq0, hr0, add_zero, add_zero] at h0
        exact hp h0
      · rw [hq0, add_zero] at h0
        have hdeg : p.natDegree = r.natDegree := by
          rw [add_eq_zero_iff_eq_neg.mp h0, Polynomial.natDegree_neg]
        exact hpr hp hr hdeg
    · rcases eq_or_ne r 0 with hr0 | hr
      · rw [hr0, add_zero] at h0
        have hdeg : p.natDegree = q.natDegree := by
          rw [add_eq_zero_iff_eq_neg.mp h0, Polynomial.natDegree_neg]
        exact hpq hp hq hdeg
      · have hdeg : (p + q).natDegree = r.natDegree := by
          have hpos : p + q = -r := by linear_combination h0
          rw [hpos, Polynomial.natDegree_neg]
        rw [natDegree_add_eq_max_of_ne (hpq hp hq)] at hdeg
        rcases max_cases p.natDegree q.natDegree with ⟨hmax, _⟩ | ⟨hmax, _⟩
        · exact hpr hp hr (hmax.symm.trans hdeg)
        · exact hqr hq hr (hmax.symm.trans hdeg)

/-- **范数等于零当且仅当函数为零**（`deg D = 4`、`3 ≠ 0`）。 -/
theorem normPoly_eq_zero_iff (hD : D.natDegree = 4) (h3 : (3 : F) ≠ 0)
    (u : CFunc3 D) :
    normPoly u = 0 ↔ u.A = 0 ∧ u.B = 0 ∧ u.C = 0 := by
  have hD0 : D ≠ 0 := by rintro rfl; simp at hD
  constructor
  · intro h
    by_contra hne
    have hne' : u.A ≠ 0 ∨ u.B ≠ 0 ∨ u.C ≠ 0 := by
      by_cases hA : u.A = 0
      · by_cases hB : u.B = 0
        · by_cases hC : u.C = 0
          · exact absurd ⟨hA, hB, hC⟩ hne
          · exact Or.inr (Or.inr hC)
        · exact Or.inr (Or.inl hB)
      · exact Or.inl hA
    -- 对角三项非零：三项次数模 `3` 分别余 `0,1,2`
    have hdiag : u.A ^ 3 + D * u.B ^ 3 + D ^ 2 * u.C ^ 3 ≠ 0 :=
      add_three_ne_zero_of_ne
        (p := u.A ^ 3) (q := D * u.B ^ 3) (r := D ^ 2 * u.C ^ 3)
        (fun hp hq => by
          rw [natDegree_cube (A := u.A) (fun hA => hp (by simp [hA]))]
          rw [natDegree_D_mul_cube hD (fun hB => hq (by simp [hB]))]
          omega)
        (fun hp hr => by
          rw [natDegree_cube (A := u.A) (fun hA => hp (by simp [hA]))]
          rw [natDegree_D_sq_mul_cube hD (fun hC => hr (by simp [hC]))]
          omega)
        (fun hq hr => by
          rw [natDegree_D_mul_cube hD (fun hB => hq (by simp [hB]))]
          rw [natDegree_D_sq_mul_cube hD (fun hC => hr (by simp [hC]))]
          omega)
        (by
          rcases hne' with hA | hB | hC
          · exact Or.inl (pow_ne_zero 3 hA)
          · exact Or.inr (Or.inl (mul_ne_zero hD0 (pow_ne_zero 3 hB)))
          · exact Or.inr (Or.inr (mul_ne_zero (pow_ne_zero 2 hD0) (pow_ne_zero 3 hC))))
    by_cases hABC : u.A ≠ 0 ∧ u.B ≠ 0 ∧ u.C ≠ 0
    · -- 全非零：对角项取最大次数，交叉项次数严格更小
      obtain ⟨hA, hB, hC⟩ := hABC
      have hdiagdeg : (u.A ^ 3 + D * u.B ^ 3 + D ^ 2 * u.C ^ 3).natDegree
          = max (3 * u.A.natDegree)
              (max (4 + 3 * u.B.natDegree) (8 + 3 * u.C.natDegree)) := by
        have h12 : (u.A ^ 3).natDegree ≠ (D * u.B ^ 3).natDegree := by
          rw [natDegree_cube hA, natDegree_D_mul_cube hD hB]; omega
        have h13 : (u.A ^ 3).natDegree ≠ (D ^ 2 * u.C ^ 3).natDegree := by
          rw [natDegree_cube hA, natDegree_D_sq_mul_cube hD hC]; omega
        have h23 : (D * u.B ^ 3).natDegree ≠ (D ^ 2 * u.C ^ 3).natDegree := by
          rw [natDegree_D_mul_cube hD hB, natDegree_D_sq_mul_cube hD hC]; omega
        rw [natDegree_add_three_eq_max h12 h13 h23,
          natDegree_cube hA, natDegree_D_mul_cube hD hB, natDegree_D_sq_mul_cube hD hC]
      have hcrossdeg := natDegree_cross hD h3 hA hB hC
      have heq : u.A ^ 3 + D * u.B ^ 3 + D ^ 2 * u.C ^ 3
          = 3 * D * u.A * u.B * u.C := by
        have h' := h
        simp only [normPoly] at h'
        linear_combination h'
      have hdegEq : (u.A ^ 3 + D * u.B ^ 3 + D ^ 2 * u.C ^ 3).natDegree
          = (3 * D * u.A * u.B * u.C).natDegree := by rw [heq]
      rw [hdiagdeg, hcrossdeg] at hdegEq
      exact (ne_of_lt (cross_degree_lt _ _ _)) hdegEq.symm
    · -- 分量有零：交叉项为零，但对角项非零
      have hABC' : u.A = 0 ∨ u.B = 0 ∨ u.C = 0 := by
        by_cases hA : u.A = 0
        · exact Or.inl hA
        · by_cases hB : u.B = 0
          · exact Or.inr (Or.inl hB)
          · by_cases hC : u.C = 0
            · exact Or.inr (Or.inr hC)
            · exact absurd ⟨hA, hB, hC⟩ hABC
      have hcross0 : 3 * D * u.A * u.B * u.C = 0 := by
        rcases hABC' with hA | hB | hC
        · simp [hA]
        · simp [hB]
        · simp [hC]
      have h' := h
      simp only [normPoly] at h'
      rw [hcross0, sub_zero] at h'
      exact hdiag h'
  · rintro ⟨hA, hB, hC⟩
    simp [normPoly, hA, hB, hC]

/-! ## 纤维零点 -/

section Finite

variable [Fintype F] [DecidableEq F]

/-- 固定 `x` 上满足 `y³ = D(x)` 且 `u(x,y)=0` 的 `y`。 -/
noncomputable def fiberZeros (u : CFunc3 D) (x : F) : Finset F :=
  Finset.univ.filter (fun y : F => y ^ 3 = D.eval x ∧ eval u x y = 0)

/-- 纤维零点数至多 `3`。 -/
theorem fiberZeros_card_le_three (u : CFunc3 D) (x : F) :
    (fiberZeros u x).card ≤ 3 := by
  classical
  set P : F[X] := Polynomial.X ^ 3 - Polynomial.C (D.eval x) with hP
  have hP0 : P ≠ 0 := by
    intro h0
    have h := Polynomial.natDegree_X_pow_sub_C (R := F) (n := 3) (a := D.eval x)
    rw [hP] at h0
    rw [h0, Polynomial.natDegree_zero] at h
    omega
  have hsub : fiberZeros u x ⊆ P.roots.toFinset := by
    intro y hy
    rw [fiberZeros, Finset.mem_filter] at hy
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0]
    show P.eval y = 0
    rw [hP]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C]
    rw [hy.2.1, sub_self]
  calc (fiberZeros u x).card ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' _
    _ = 3 := by rw [hP]; exact Polynomial.natDegree_X_pow_sub_C (a := D.eval x)

end Finite

end CFunc3

end FormalDerivativeRiemann
