import FormalDerivativeRiemann.KummerCubicTwistTotal
import FormalDerivativeRiemann.KummerCubicBombieriMain

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 三扭曲曲线的上界与单曲线下界（逻辑块 S8b-5c4）

* `pointCount_twist_le_sqrt`：`c ≠ 0` 时曲线 `y³ = c·D(x)` 的点数
  `≤ q + (3p+1)√q + 4`（把 `c·D` 写成 `C c * D`，复用 `pointCount_le_sqrt`）；
* `pointCount_twist_ge_sqrt`：`g` 非立方、`c ∈ {1, g, g²}` 时
  `N_c ≥ q − 2(3p+1)√q − 8`（三条曲线上界 + 总和 `3q`）。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

section TwistBound

variable {ω : F} (hω : ω ^ 2 + ω + 1 = 0) (h3F : (3 : F) ≠ 0)

include hω h3F

/-- 扭曲曲线 `y³ = c·D(x)` 的单曲线上界（`c ≠ 0`）。 -/
theorem pointCount_twist_le_sqrt {D : F[X]} (hD : D.natDegree = 4)
    (p k : ℕ) [Fact p.Prime] [CharP F p] (hp1 : p % 3 = 1) (hk : 1 ≤ k)
    (hcard : Fintype.card F = p ^ (6 * k)) {c : F} (hc : c ≠ 0) :
    ((Finset.univ.filter (fun pt : F × F => pt.2 ^ 3 = c * D.eval pt.1)).card : ℝ)
      ≤ (Fintype.card F : ℝ)
        + (3 * p + 1) * Real.sqrt (Fintype.card F) + 4 := by
  have hdeg : (Polynomial.C c * D).natDegree = 4 := by
    rw [Polynomial.natDegree_C_mul hc, hD]
  have hmain := pointCount_le_sqrt (D := Polynomial.C c * D) hdeg p k hp1 hk hcard hω h3F
  simpa only [Polynomial.eval_mul, Polynomial.eval_C] using hmain

/-- **单曲线下界**：`c ∈ {1, g, g²}` 时 `N_c ≥ q − 2(3p+1)√q − 8`。 -/
theorem pointCount_twist_ge_sqrt {D : F[X]} (hD : D.natDegree = 4)
    (p k : ℕ) [Fact p.Prime] [CharP F p] (hp1 : p % 3 = 1) (hk : 1 ≤ k)
    (hcard : Fintype.card F = p ^ (6 * k))
    {g : Fˣ} (hg : ¬∃ u : Fˣ, u ^ 3 = g)
    (c : F) (hc : c = 1 ∨ c = (g : F) ∨ c = ((g ^ 2 : Fˣ) : F)) :
    (Fintype.card F : ℝ)
        - 2 * (3 * p + 1) * Real.sqrt (Fintype.card F) - 8
      ≤ ((Finset.univ.filter (fun pt : F × F => pt.2 ^ 3 = c * D.eval pt.1)).card : ℝ) := by
  classical
  set N1 : ℕ :=
    (Finset.univ.filter (fun pt : F × F => pt.2 ^ 3 = D.eval pt.1)).card with hN1
  set Ng : ℕ :=
    (Finset.univ.filter (fun pt : F × F => pt.2 ^ 3 = (g : F) * D.eval pt.1)).card with hNg
  set Ng2 : ℕ :=
    (Finset.univ.filter
      (fun pt : F × F => pt.2 ^ 3 = ((g ^ 2 : Fˣ) : F) * D.eval pt.1)).card with hNg2
  have hsum : (N1 : ℝ) + (Ng : ℝ) + (Ng2 : ℝ) = 3 * (Fintype.card F : ℝ) := by
    have h := congrArg (fun m : ℕ => (m : ℝ)) (sum_pointCount_twists hω h3F D hg)
    rw [← hN1, ← hNg, ← hNg2] at h
    push_cast at h ⊢
    linarith
  have hU1 : (N1 : ℝ) ≤ (Fintype.card F : ℝ)
      + (3 * p + 1) * Real.sqrt (Fintype.card F) + 4 := by
    have h := pointCount_twist_le_sqrt hω h3F hD p k hp1 hk hcard
      (c := (1 : F)) one_ne_zero
    simpa [hN1, one_mul] using h
  have hUg : (Ng : ℝ) ≤ (Fintype.card F : ℝ)
      + (3 * p + 1) * Real.sqrt (Fintype.card F) + 4 := by
    have h := pointCount_twist_le_sqrt hω h3F hD p k hp1 hk hcard
      (c := (g : F)) (Units.ne_zero g)
    simpa [hNg] using h
  have hUg2 : (Ng2 : ℝ) ≤ (Fintype.card F : ℝ)
      + (3 * p + 1) * Real.sqrt (Fintype.card F) + 4 := by
    have h := pointCount_twist_le_sqrt hω h3F hD p k hp1 hk hcard
      (c := ((g ^ 2 : Fˣ) : F)) (Units.ne_zero (g ^ 2))
    simpa [hNg2] using h
  rcases hc with rfl | rfl | rfl
  · have hgoal : ((Finset.univ.filter
        (fun pt : F × F => pt.2 ^ 3 = (1 : F) * D.eval pt.1)).card : ℝ) = (N1 : ℝ) := by
      simp [hN1, one_mul]
    rw [hgoal]
    linarith
  · have hgoal : ((Finset.univ.filter
        (fun pt : F × F => pt.2 ^ 3 = (g : F) * D.eval pt.1)).card : ℝ) = (Ng : ℝ) := by
      simp [hNg]
    rw [hgoal]
    linarith
  · have hgoal : ((Finset.univ.filter
        (fun pt : F × F => pt.2 ^ 3 = ((g ^ 2 : Fˣ) : F) * D.eval pt.1)).card : ℝ)
        = (Ng2 : ℝ) := by
      simp [hNg2]
    rw [hgoal]
    linarith

end TwistBound

end FormalDerivativeRiemann
