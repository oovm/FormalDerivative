/-
# 𝔽₅ 剩余域上的逐位计算

设计文档 15 的表格的 Lean 版本。

- 商环关系：`root² = 2`（`X²-2`）、`root² = -2`（`X²+2`）、
  `root³ + 3root² + 2root + 2 = 0`（三次式）。
- 无根性：`X³ + 2X + 1`、`X² ± 2` 在 𝔽₅ 上无根。
- 显式模型 `(a,b) = a + bα`（α² = 2 或 3）中的幂次计算：
  `T - 2` 惰性位 `(s-1)^12 = 1`；`T + 2` 惰性位 `(s-1)^12 = -1`。
  模型乘法与商环乘法经 `to25`、`to25b` 相容，故幂次结论落在 `AdjoinRoot` 中。
- 三次式的模型 `(a,b,c) = a + bβ + cβ²`（β³ = 2β² + 3β + 3）计算
  `(β-1)^62 = (β+1)^62 = -1`。
-/

import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace FormalDerivativeLanglands
namespace ResidueFields

open Polynomial

/-! ## 商环中的根关系 -/

/-- `X² - 2` 的根满足 `s² = 2`。 -/
theorem root_sq_two :
    (AdjoinRoot.root (X ^ 2 - 2 : (ZMod 5)[X])) ^ 2 =
      algebraMap (ZMod 5) (AdjoinRoot (X ^ 2 - 2 : (ZMod 5)[X])) 2 := by
  have h := AdjoinRoot.eval₂_root (X ^ 2 - 2 : (ZMod 5)[X])
  have h' : (AdjoinRoot.root (X ^ 2 - 2 : (ZMod 5)[X])) ^ 2 - 2 = 0 := by simpa using h
  rw [sub_eq_zero.mp h']
  exact (map_ofNat (algebraMap (ZMod 5) (AdjoinRoot (X ^ 2 - 2 : (ZMod 5)[X]))) 2).symm

/-- `X² + 2` 的根满足 `s² = -2`。 -/
theorem root_sq_neg_two :
    (AdjoinRoot.root (X ^ 2 + 2 : (ZMod 5)[X])) ^ 2 =
      -(algebraMap (ZMod 5) (AdjoinRoot (X ^ 2 + 2 : (ZMod 5)[X])) 2) := by
  have h := AdjoinRoot.eval₂_root (X ^ 2 + 2 : (ZMod 5)[X])
  have h' : (AdjoinRoot.root (X ^ 2 + 2 : (ZMod 5)[X])) ^ 2 + 2 = 0 := by simpa using h
  have h'' : (AdjoinRoot.root (X ^ 2 + 2 : (ZMod 5)[X])) ^ 2 = -2 :=
    add_eq_zero_iff_eq_neg.mp h'
  rw [h'', ← map_ofNat (algebraMap (ZMod 5) (AdjoinRoot (X ^ 2 + 2 : (ZMod 5)[X]))) 2]

/-- 三次式的根满足 `s³ + 3s² + 2s + 2 = 0`。 -/
theorem root_cubic :
    (AdjoinRoot.root (X ^ 3 + 3 * X ^ 2 + 2 * X + 2 : (ZMod 5)[X])) ^ 3 +
      3 * (AdjoinRoot.root (X ^ 3 + 3 * X ^ 2 + 2 * X + 2 : (ZMod 5)[X])) ^ 2 +
      2 * AdjoinRoot.root (X ^ 3 + 3 * X ^ 2 + 2 * X + 2 : (ZMod 5)[X]) + 2 = 0 := by
  have h := AdjoinRoot.eval₂_root (X ^ 3 + 3 * X ^ 2 + 2 * X + 2 : (ZMod 5)[X])
  simpa using h

/-! ## 无根性 -/

/-- `X³ + 2X + 1` 在 𝔽₅ 中无根。 -/
theorem cubic_no_root : ∀ x : ZMod 5, x ^ 3 + 2 * x + 1 ≠ 0 := by
  decide

/-- `X² - 2` 在 𝔽₅ 中无根（`T - 2` 惰性）。 -/
theorem quadratic_two_no_root : ∀ x : ZMod 5, x ^ 2 - 2 ≠ 0 := by
  decide

/-- `X² + 2` 在 𝔽₅ 中无根（`T + 2` 惰性）。 -/
theorem quadratic_neg_two_no_root : ∀ x : ZMod 5, x ^ 2 + 2 ≠ 0 := by
  decide

/-! ## `α² = 2` 的模型 -/

/-- 模型乘法：`(a + bα)(c + dα) = (ac + 2bd) + (ad + bc)α`。 -/
def mul25 (x y : ZMod 5 × ZMod 5) : ZMod 5 × ZMod 5 :=
  (x.1 * y.1 + 2 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- 模型幂。 -/
def pow25 : ℕ → ZMod 5 × ZMod 5 → ZMod 5 × ZMod 5
  | 0, _ => (1, 0)
  | n + 1, x => mul25 x (pow25 n x)

/-- 模型到商环：`(a,b) ↦ a + b·root`。 -/
noncomputable def to25 (x : ZMod 5 × ZMod 5) : AdjoinRoot (X ^ 2 - 2 : (ZMod 5)[X]) :=
  algebraMap (ZMod 5) (AdjoinRoot (X ^ 2 - 2 : (ZMod 5)[X])) x.1 +
    algebraMap (ZMod 5) (AdjoinRoot (X ^ 2 - 2 : (ZMod 5)[X])) x.2 *
      AdjoinRoot.root (X ^ 2 - 2 : (ZMod 5)[X])

/-- 模型乘法与商环乘法相容。 -/
theorem to25_mul (x y : ZMod 5 × ZMod 5) : to25 (mul25 x y) = to25 x * to25 y := by
  unfold to25 mul25
  push_cast
  ring_nf
  rw [root_sq_two]
  ring

/-- 模型幂与商环幂相容。 -/
theorem to25_pow : ∀ (n : ℕ) (x : ZMod 5 × ZMod 5), to25 (pow25 n x) = to25 x ^ n
  | 0, x => by
    rw [pow25, pow_zero]
    unfold to25
    simp
  | n + 1, x => by
    have h1 : to25 (pow25 (n + 1) x) = to25 x * to25 (pow25 n x) := by
      rw [pow25, to25_mul]
    calc to25 (pow25 (n + 1) x)
        = to25 x * to25 (pow25 n x) := h1
      _ = to25 x * to25 x ^ n := congrArg (fun t => to25 x * t) (to25_pow n x)
      _ = to25 x ^ (n + 1) := (pow_succ' (to25 x) n).symm

/-- `s² = 2` 时 `(s-1)^12 = 1`：`pow25 12 (4,1) = (1,0)`。 -/
theorem pow25_twelve : pow25 12 (4, 1) = (1, 0) := by
  decide

/-- 商环版本：`X² - 2` 中 `(4 + s)^12 = 1`，其中 `4 = -1`。 -/
theorem F25_two_pow12 : (to25 (4, 1)) ^ 12 = 1 := by
  have h := to25_pow 12 (4, 1)
  rw [pow25_twelve] at h
  simpa [to25] using h.symm

/-! ## `α² = 3` 的模型 -/

/-- 模型乘法：`(a + bα)(c + dα) = (ac - 2bd) + (ad + bc)α`（`3 = -2`）。 -/
def mul25b (x y : ZMod 5 × ZMod 5) : ZMod 5 × ZMod 5 :=
  (x.1 * y.1 + (-2) * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- 模型幂。 -/
def pow25b : ℕ → ZMod 5 × ZMod 5 → ZMod 5 × ZMod 5
  | 0, _ => (1, 0)
  | n + 1, x => mul25b x (pow25b n x)

/-- 模型到商环：`(a,b) ↦ a + b·root`。 -/
noncomputable def to25b (x : ZMod 5 × ZMod 5) : AdjoinRoot (X ^ 2 + 2 : (ZMod 5)[X]) :=
  algebraMap (ZMod 5) (AdjoinRoot (X ^ 2 + 2 : (ZMod 5)[X])) x.1 +
    algebraMap (ZMod 5) (AdjoinRoot (X ^ 2 + 2 : (ZMod 5)[X])) x.2 *
      AdjoinRoot.root (X ^ 2 + 2 : (ZMod 5)[X])

/-- 模型乘法与商环乘法相容（`α² = -2`）。 -/
theorem to25b_mul (x y : ZMod 5 × ZMod 5) : to25b (mul25b x y) = to25b x * to25b y := by
  unfold to25b mul25b
  push_cast
  ring_nf
  rw [root_sq_neg_two]
  ring

/-- 模型幂与商环幂相容。 -/
theorem to25b_pow : ∀ (n : ℕ) (x : ZMod 5 × ZMod 5), to25b (pow25b n x) = to25b x ^ n
  | 0, x => by
    rw [pow25b, pow_zero]
    unfold to25b
    simp
  | n + 1, x => by
    have h1 : to25b (pow25b (n + 1) x) = to25b x * to25b (pow25b n x) := by
      rw [pow25b, to25b_mul]
    calc to25b (pow25b (n + 1) x)
        = to25b x * to25b (pow25b n x) := h1
      _ = to25b x * to25b x ^ n := congrArg (fun t => to25b x * t) (to25b_pow n x)
      _ = to25b x ^ (n + 1) := (pow_succ' (to25b x) n).symm

/-- `s² = 3` 时 `(s-1)^12 = -1`：`pow25b 12 (4,1) = (4,0)`。 -/
theorem pow25b_twelve : pow25b 12 (4, 1) = (4, 0) := by
  decide

/-- 商环版本：`X² + 2` 中 `(4 + s)^12 = -1`，其中 `4 = -1`。 -/
theorem F25_neg_two_pow12 : (to25b (4, 1)) ^ 12 = -1 := by
  have h := to25b_pow 12 (4, 1)
  rw [pow25b_twelve] at h
  have h0 : to25b (4, 0) =
      algebraMap (ZMod 5) (AdjoinRoot (X ^ 2 + 2 : (ZMod 5)[X])) (4 : ZMod 5) := by
    unfold to25b
    simp
  rw [h0] at h
  have h4 : algebraMap (ZMod 5) (AdjoinRoot (X ^ 2 + 2 : (ZMod 5)[X])) (4 : ZMod 5) = -1 := by
    rw [show (4 : ZMod 5) = -1 by decide, map_neg, map_one]
  rw [h4] at h
  exact h.symm

/-! ## 三次式的模型 -/

/-- 模型乘法：用 `β³ = 2β² + 3β + 3`、`β⁴ = 2β² + 4β + 1` 化简。 -/
def mul125 (x y : ZMod 5 × ZMod 5 × ZMod 5) : ZMod 5 × ZMod 5 × ZMod 5 :=
  let a := x.1; let b := x.2.1; let c := x.2.2
  let d := y.1; let e := y.2.1; let f := y.2.2
  (a * d + 3 * (b * f + c * e) + c * f,
   a * e + b * d + 3 * (b * f + c * e) + 4 * c * f,
   a * f + b * e + c * d + 2 * (b * f + c * e) + 2 * c * f)

/-- 模型幂。 -/
def pow125 : ℕ → ZMod 5 × ZMod 5 × ZMod 5 → ZMod 5 × ZMod 5 × ZMod 5
  | 0, _ => (1, 0, 0)
  | n + 1, x => mul125 x (pow125 n x)

section HighRecDepth

set_option maxRecDepth 100000

/-- `(s-1)^62 = -1` 的模型计算。 -/
theorem pow125_sixty_two : pow125 62 (4, 1, 0) = (4, 0, 0) := by
  decide

/-- `(s+1)^62 = -1` 的模型计算。 -/
theorem pow125_sixty_two_add : pow125 62 (1, 1, 0) = (4, 0, 0) := by
  decide

end HighRecDepth

end ResidueFields

end FormalDerivativeLanglands
