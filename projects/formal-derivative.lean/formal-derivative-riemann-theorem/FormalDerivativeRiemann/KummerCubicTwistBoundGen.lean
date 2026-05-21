import FormalDerivativeRiemann.KummerCubicBombieriMainGen

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 三扭曲曲线的上界：任意次数（逻辑块 S30）

把 S8b-5c4 的 `pointCount_twist_le_sqrt` 从 `deg D = 4` 推广到任意 `deg D = d`：

`c ≠ 0` 时曲线 `y³ = c·D(x)` 的点数 `≤ q + (2dp+p+1)√q + d`
（把 `c·D` 写成 `C c * D`，复用 S29 的 `pointCount_le_sqrt_gen`）。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

section TwistBoundGen

variable {ω : F} (hω : ω ^ 2 + ω + 1 = 0) (h3F : (3 : F) ≠ 0)

include hω h3F

/-- 扭曲曲线 `y³ = c·D(x)` 的单曲线上界（任意 `d`，`c ≠ 0`）。 -/
theorem pointCount_twist_le_sqrt_gen {D : F[X]} {d : ℕ}
    (p k : ℕ) [Fact p.Prime] [CharP F p]
    (hD : D.natDegree = d) (hd : d % 3 ≠ 0) (hd2 : 2 ≤ d) (hdp : d ≤ p)
    (hp1 : p % 3 = 1) (hk : 1 ≤ k)
    (hcard : Fintype.card F = p ^ (6 * k)) {c : F} (hc : c ≠ 0) :
    ((Finset.univ.filter (fun pt : F × F => pt.2 ^ 3 = c * D.eval pt.1)).card : ℝ)
      ≤ (Fintype.card F : ℝ)
        + (2 * d * p + p + 1) * Real.sqrt (Fintype.card F) + d := by
  have hdeg : (Polynomial.C c * D).natDegree = d := by
    rw [Polynomial.natDegree_C_mul hc, hD]
  have hmain := pointCount_le_sqrt_gen (D := Polynomial.C c * D) p k
    hdeg hd hd2 hdp hp1 hk hcard hω h3F
  simpa only [Polynomial.eval_mul, Polynomial.eval_C] using hmain

end TwistBoundGen

end FormalDerivativeRiemann
