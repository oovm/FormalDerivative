import FormalDerivativeSchanuel.Positive.OmegaTranscendGen

/-!
# 一般有限域上的 ABP 提升判据接口（25 号 · 第 4 步·专门化）

按 25 号，第一版把 **Anderson–Brownawell–Papanikolas 提升判据**
（*Determination of the algebraic relations among special Γ-values in positive
characteristic*, Annals of Math. 160 (2004), Theorem 3.1.1）作为外部数学输入登记为
具名命题 `ABPLiftingG`：若 `P ∈ F[t][Y]` 非零且点值满足 `P(θ, Ω(θ)) = 0`，
则 `P(t, Ω(t)) ≡ 0` 作为函数恒等式。

* 定义 `F[t][Y] → k∞[t][Y]` 的提升 `abpLiftG`（单射）与点值求值 `evalAtThetaG`；
* 登记 `ABPLiftingG`；
* 在 `ABPLiftingG` 下证明非零 `F[t][Y]` 多项式不能在 `(θ, Ω(θ))` 处取零，
  与 `omegaSeriesG_transcendental` 矛盾。

这是 q=2 版 `Positive.OmegaABP` 的一般化。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace OmegaGen

open Filter Polynomial
open scoped Topology WithZeroTopology

variable (F : Type*) [Field F] [Fintype F]

/-! ## 系数提升与点值求值 -/

/-- 把 `F[t][Y]` 的多项式提升到 `k∞[t][Y]`（系数经 `F → k∞` 嵌入）。 -/
noncomputable def abpLiftG (P : Polynomial (Polynomial F)) :
    Polynomial (Polynomial (LaurentSeries F)) :=
  P.map (Polynomial.mapRingHom (algebraMap F (LaurentSeries F)))

/-- 提升保持零。 -/
@[simp]
theorem abpLiftG_zero : abpLiftG F 0 = 0 := by
  simp [abpLiftG]

/-- 提升是单射（`F → k∞` 单射）。 -/
theorem abpLiftG_injective : Function.Injective (abpLiftG F) := by
  intro P Q h
  exact Polynomial.map_injective _
    (Polynomial.map_injective (algebraMap F (LaurentSeries F))
      (RingHom.injective (algebraMap F (LaurentSeries F)))) h

/-- **点值求值**：`P(θ, Ω(θ))`。 -/
noncomputable def evalAtThetaG (P : Polynomial (Polynomial (LaurentSeries F))) :
    LaurentSeries F :=
  (P.eval (Polynomial.C (omegaAtThetaG F))).eval (thetaG F)

/-! ## ABP 判据与点值超越性 -/

/-- **ABP 提升判据**（第一版外部数学输入，ABP 2004, Theorem 3.1.1 的 `F[t]` 实例）：
`F[t][Y]` 中的非零点值关系必为函数恒等式。 -/
def ABPLiftingG : Prop :=
  ∀ P : Polynomial (Polynomial F), P ≠ 0 →
    evalAtThetaG F (abpLiftG F P) = 0 →
      polySubstG F (abpLiftG F P) (omegaSeriesG F) = 0

/-- **点值超越性（条件）**：在 ABP 判据下，非零 `F[t][Y]` 多项式不能在
`(θ, Ω(θ))` 处取零。 -/
theorem value_transcendentalG_of_abp (hABP : ABPLiftingG F) :
    ∀ P : Polynomial (Polynomial F), P ≠ 0 → evalAtThetaG F (abpLiftG F P) ≠ 0 := by
  intro P hP hzero
  have hfun : polySubstG F (abpLiftG F P) (omegaSeriesG F) = 0 := hABP P hP hzero
  have hlift : abpLiftG F P = 0 := eq_zero_of_polySubstG_eq_zero F (abpLiftG F P) hfun
  exact hP (abpLiftG_injective F (by rw [hlift, abpLiftG_zero]))

/-- **点值关系为零当且仅当多项式为零**（在 ABP 判据下）。 -/
theorem value_eq_zero_iff_of_abpG (hABP : ABPLiftingG F)
    (P : Polynomial (Polynomial F)) :
    evalAtThetaG F (abpLiftG F P) = 0 ↔ P = 0 := by
  constructor
  · intro h
    by_contra hP
    exact value_transcendentalG_of_abp F hABP P hP h
  · rintro rfl
    simp [evalAtThetaG, abpLiftG]

end OmegaGen
end Positive
end FormalDerivativeSchanuel
