import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Rat.Denumerable
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp

import FormalDerivativeFermat.FunctionField.DavenportStothers

/-!
# 一个关系、两个权重：乘法恒等式与加法缺陷

取关系 `F = X^3 - Y^2`。在形式乘法层面，任取对数权重 `ℓ`（在非零元素上满足
`ℓ (a * b) = ℓ a + ℓ b`），能无条件写出的只有

`Ξ_ℓ = 3 ℓ(X) - 2 ℓ(Y)`。

**这一步没有权利对减号求导**：乘法律不提供任何关于加法的信息。
选定一个域解释符号后，令 `D_ℓ a = a * ℓ a`，把“权重能否读懂题目的加法关系”
交给缺陷项

`Δ_ℓ = D_ℓ(X^3) - D_ℓ(Y^2) - D_ℓ(F)`。

只用乘法律与关系 `F = X^3 - Y^2` 即得可搬运的恒等式

`Y^2 Ξ_ℓ = F (ℓ(F) - 3 ℓ(X)) + Δ_ℓ`。

本文件在同一条关系上对照两个权重：

* `ℓ = deg`：`Ξ_ℓ = 0`，但 `Δ_ℓ = 4 F ≠ 0`。乘法权重完全合法，
  却看不见相减后留下的二次项。
* `ℓ = g'/g`（任意特征零域上的导子 `D`）：`Δ_ℓ = 0`，恒等式退化为
  `Y (3 X' Y - 2 X Y') = X F' - 3 X' F`，即平方立方差的分母清空形式。

最后的数量界 `deg F ≥ m + 1` 还要用到普通导子的降次数上界；
它不是形式乘积律赠送的信息，见 `DavenportStothers.lean`。
-/

open Polynomial

namespace FormalDerivative

/-! ## 可搬运的加权恒等式 -/

section General

variable {A : Type*} [CommRing A]

/-- 加权乘法映射 `D_ℓ a = a * ℓ a`。 -/
noncomputable def weightedMul (ℓ : A → A) (a : A) : A :=
  a * ℓ a

/-- 权重差 `Ξ_ℓ = 3 ℓ(X) - 2 ℓ(Y)`：只用到乘法与幂。 -/
noncomputable def weightGap (ℓ : A → A) (X Y : A) : A :=
  3 * ℓ X - 2 * ℓ Y

/-- 加法缺陷 `Δ_ℓ = D_ℓ(X^3) - D_ℓ(Y^2) - D_ℓ(F)`。 -/
noncomputable def relationDefect (ℓ : A → A) (X Y F : A) : A :=
  weightedMul ℓ (X ^ 3) - weightedMul ℓ (Y ^ 2) - weightedMul ℓ F

/-- 主恒等式：只用乘法权重在幂上的取值与关系 `F = X^3 - Y^2`，
不预设 `ℓ` 对加法相容。 -/
theorem weighted_relation_identity (ℓ : A → A) {X Y F : A}
    (hX3 : ℓ (X ^ 3) = 3 * ℓ X) (hY2 : ℓ (Y ^ 2) = 2 * ℓ Y)
    (hF : F = X ^ 3 - Y ^ 2) :
    Y ^ 2 * weightGap ℓ X Y = F * (ℓ F - 3 * ℓ X) + relationDefect ℓ X Y F := by
  subst hF
  unfold weightGap relationDefect weightedMul
  rw [hX3, hY2]
  ring

end General

/-! ## 乘法律给出的幂律 -/

section LogPow

variable {A : Type*} [CommRing A] [NoZeroDivisors A]

/-- 只对非零元素要求乘法加性的权重，在正幂上满足 `ℓ(a^n) = n ℓ(a)`。 -/
theorem log_pow_of_mul (ℓ : A → A)
    (hlog : ∀ a b : A, a ≠ 0 → b ≠ 0 → ℓ (a * b) = ℓ a + ℓ b)
    {a : A} (ha : a ≠ 0) (n : ℕ) (hn : 0 < n) :
    ℓ (a ^ n) = n * ℓ a := by
  induction n with
  | zero => omega
  | succ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn'
      · simp
      · rw [pow_succ, hlog (a ^ n) a (pow_ne_zero n ha) ha, ih hn']
        push_cast
        ring

end LogPow

/-! ## 权重二：对数导数 `g'/g`，缺陷为零 -/

section LogDeriv

variable {L : Type*} [Field L]

/-- 对数导数权重 `ℓ(g) = D g / g`（`D` 为特征零域上的导子）。 -/
noncomputable def logWeight (D : Derivation L L L) (a : L) : L :=
  D a / a

/-- `g'/g` 在非零元素上满足乘法加性。 -/
theorem logWeight_mul (D : Derivation L L L) {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) :
    logWeight D (a * b) = logWeight D a + logWeight D b := by
  unfold logWeight
  rw [Derivation.leibniz]
  simp only [smul_eq_mul]
  field_simp [ha, hb]
  ring

/-- `D_ℓ a = a * (D a / a) = D a`：加权乘法映射就是导子本身。 -/
theorem logWeight_self_mul (D : Derivation L L L) {a : L} (ha : a ≠ 0) :
    a * logWeight D a = D a := by
  unfold logWeight
  field_simp [ha]

/-- 对数导数权重的幂律。 -/
theorem logWeight_pow (D : Derivation L L L) {a : L} (ha : a ≠ 0) (n : ℕ) (hn : 0 < n) :
    logWeight D (a ^ n) = n * logWeight D a :=
  log_pow_of_mul (logWeight D) (fun _ _ ha hb => logWeight_mul D ha hb) ha n hn

/-- 对数导数与关系相容：`Δ_ℓ = 0`。 -/
theorem logWeight_defect_zero (D : Derivation L L L) {X Y F : L}
    (hX : X ≠ 0) (hY : Y ≠ 0) (hF0 : F ≠ 0) (hF : F = X ^ 3 - Y ^ 2) :
    relationDefect (logWeight D) X Y F = 0 := by
  unfold relationDefect weightedMul
  rw [logWeight_self_mul D (pow_ne_zero 3 hX), logWeight_self_mul D (pow_ne_zero 2 hY),
    logWeight_self_mul D hF0]
  rw [hF, Derivation.map_sub]
  ring

/-- 缺陷为零时，主恒等式退化为无缺陷形式。 -/
theorem logWeight_relation_identity (D : Derivation L L L) {X Y F : L}
    (hX : X ≠ 0) (hY : Y ≠ 0) (hF0 : F ≠ 0) (hF : F = X ^ 3 - Y ^ 2) :
    Y ^ 2 * weightGap (logWeight D) X Y =
      F * (logWeight D F - 3 * logWeight D X) := by
  rw [weighted_relation_identity (logWeight D) (logWeight_pow D hX 3 (by norm_num))
    (logWeight_pow D hY 2 (by norm_num)) hF,
    logWeight_defect_zero D hX hY hF0 hF, add_zero]

/-- `Ξ_ℓ` 与清分母量 `W` 的关系：`Ξ_ℓ * (X Y) = 3 X' Y - 2 X Y'`。 -/
theorem logWeight_gap_mul (D : Derivation L L L) {X Y : L} (hX : X ≠ 0) (hY : Y ≠ 0) :
    weightGap (logWeight D) X Y * (X * Y) = 3 * D X * Y - 2 * X * D Y := by
  unfold weightGap logWeight
  field_simp [hX, hY]

/-- 清分母后的对数导数恒等式，即平方立方差的 `Y W = X F' - 3 X' F`。 -/
theorem logWeight_cleared (D : Derivation L L L) {X Y F : L}
    (hF : F = X ^ 3 - Y ^ 2) :
    Y * (3 * D X * Y - 2 * X * D Y) = X * D F - 3 * D X * F := by
  rw [hF, Derivation.map_sub, Derivation.leibniz_pow, Derivation.leibniz_pow]
  simp only [smul_eq_mul]
  ring

end LogDeriv

/-! ## 权重一：次数 `ℓ = deg`，缺陷非零 -/

section DegWeight

/-- 次数权重 `ℓ(g) = C (deg g)`。 -/
noncomputable def degWeight (p : ℚ[X]) : ℚ[X] :=
  Polynomial.C (p.natDegree : ℚ)

/-- 次数权重在非零多项式的乘积上满足乘法加性。 -/
theorem degWeight_mul {p q : ℚ[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    degWeight (p * q) = degWeight p + degWeight q := by
  unfold degWeight
  rw [Polynomial.natDegree_mul hp hq, Nat.cast_add, Polynomial.C_add]

/-- 次数权重的幂律。 -/
theorem degWeight_pow {p : ℚ[X]} (hp : p ≠ 0) (n : ℕ) (hn : 0 < n) :
    degWeight (p ^ n) = n * degWeight p :=
  log_pow_of_mul degWeight (fun _ _ hp hq => degWeight_mul hp hq) hp n hn

/-- 验收多项式：`X = t^2 + 1`。 -/
noncomputable def exampleX : ℚ[X] := Polynomial.X ^ 2 + 1

/-- 验收多项式：`Y = t^3 + (3/2) t`。 -/
noncomputable def exampleY : ℚ[X] :=
  Polynomial.X ^ 3 + Polynomial.C (3 / 2) * Polynomial.X

/-- 验收余项：`F = 1 + (3/4) t^2`。 -/
noncomputable def exampleF : ℚ[X] := Polynomial.C (3 / 4) * Polynomial.X ^ 2 + 1

theorem exampleX_deg : exampleX.natDegree = 2 := by
  unfold exampleX
  compute_degree!

theorem exampleY_deg : exampleY.natDegree = 3 := by
  unfold exampleY
  compute_degree!

theorem exampleF_deg : exampleF.natDegree = 2 := by
  unfold exampleF
  compute_degree!

theorem exampleX_ne_zero : exampleX ≠ 0 := by
  intro h
  have h2 := exampleX_deg
  rw [h, Polynomial.natDegree_zero] at h2
  omega

theorem exampleY_ne_zero : exampleY ≠ 0 := by
  intro h
  have h2 := exampleY_deg
  rw [h, Polynomial.natDegree_zero] at h2
  omega

theorem exampleF_ne_zero : exampleF ≠ 0 := by
  intro h
  have h2 := exampleF_deg
  rw [h, Polynomial.natDegree_zero] at h2
  omega

theorem exampleX_degWeight : degWeight exampleX = 2 := by
  unfold degWeight
  rw [exampleX_deg]
  rfl

theorem exampleY_degWeight : degWeight exampleY = 3 := by
  unfold degWeight
  rw [exampleY_deg]
  rfl

theorem exampleF_degWeight : degWeight exampleF = 2 := by
  unfold degWeight
  rw [exampleF_deg]
  rfl

theorem exampleX3_degWeight : degWeight (exampleX ^ 3) = 6 := by
  rw [degWeight_pow exampleX_ne_zero 3 (by norm_num), exampleX_degWeight]
  norm_num

theorem exampleY2_degWeight : degWeight (exampleY ^ 2) = 6 := by
  rw [degWeight_pow exampleY_ne_zero 2 (by norm_num), exampleY_degWeight]
  norm_num

/-- 同一个关系 `F = X^3 - Y^2` 取分母清空形式（在 `ℚ` 上逐点验证）。 -/
theorem exampleF_eq : exampleF = exampleX ^ 3 - exampleY ^ 2 := by
  unfold exampleF exampleX exampleY
  apply Polynomial.funext
  intro x
  simp
  ring

/-- 次数权重下 `Ξ_ℓ = 3·2 - 2·3 = 0`。 -/
theorem example_deg_gap : weightGap degWeight exampleX exampleY = 0 := by
  unfold weightGap
  rw [exampleX_degWeight, exampleY_degWeight]
  norm_num

/-- 次数权重下缺陷为 `Δ_ℓ = 4 F`：它看见了相减后留下的次数。 -/
theorem example_deg_defect :
    relationDefect degWeight exampleX exampleY exampleF = 4 * exampleF := by
  unfold relationDefect weightedMul
  rw [exampleX3_degWeight, exampleY2_degWeight, exampleF_degWeight, exampleF_eq]
  ring

/-- `Δ_ℓ ≠ 0`：次数权重对这条加法关系不相容。 -/
theorem example_deg_defect_ne_zero :
    relationDefect degWeight exampleX exampleY exampleF ≠ 0 := by
  rw [example_deg_defect]
  exact mul_ne_zero (by norm_num : (4 : ℚ[X]) ≠ 0) exampleF_ne_zero

/-- 同一恒等式在次数权重上的实例：`Ξ = 0` 而缺陷吸收全部信息。 -/
theorem example_deg_identity :
    exampleY ^ 2 * weightGap degWeight exampleX exampleY =
      exampleF * (degWeight exampleF - 3 * degWeight exampleX) +
        relationDefect degWeight exampleX exampleY exampleF := by
  refine weighted_relation_identity degWeight ?_ ?_ exampleF_eq
  · rw [exampleX3_degWeight, exampleX_degWeight]
    norm_num
  · rw [exampleY2_degWeight, exampleY_degWeight]
    norm_num

/-- 多项式导数与关系相容：同一条关系的导数缺陷为零。 -/
theorem example_deriv_defect_zero :
    (exampleX ^ 3).derivative - (exampleY ^ 2).derivative - exampleF.derivative = 0 := by
  rw [exampleF_eq, Polynomial.derivative_sub]
  ring

/-- 对数导数分支的清分母量：`W = 3 X' Y - 2 X Y' = -3`。 -/
theorem example_dsW : dsW exampleX exampleY = Polynomial.C (-3) := by
  unfold dsW exampleX exampleY
  simp
  apply Polynomial.funext
  intro x
  simp
  ring

/-- `W ≠ 0`：同一组多项式在对数导数权重下 `Ξ_ℓ ≠ 0`。 -/
theorem example_dsW_ne_zero : dsW exampleX exampleY ≠ 0 := by
  rw [example_dsW]
  exact Polynomial.C_ne_zero.mpr (by norm_num)

end DegWeight

end FormalDerivative
