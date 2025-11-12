import FormalDerivativeSchanuel.Positive.OmegaTranscend
import FormalDerivativeSchanuel.Positive.OmegaValueEval

/-!
# ABP 提升判据接口（25 号 · 第 4 步·专门化，q = 2）

按 25 号，第一版把 **Anderson–Brownawell–Papanikolas 提升判据**
（*Determination of the algebraic relations among special Γ-values in positive
characteristic*, Annals of Math. 160 (2004), Theorem 3.1.1）作为外部数学输入登记为
具名命题 `ABPLifting`：若 `P ∈ F₂[t][Y]` 非零且点值满足 `P(θ, Ω(θ)) = 0`，
则 `P(t, Ω(t)) ≡ 0` 作为函数恒等式。

本块：
* 定义 `F₂[t][Y] → k∞[t][Y]` 的提升 `abpLift`（系数环嵌入诱导，单射）；
* 定义点值求值 `evalAtTheta P = P(θ, Ω(θ))`；
* 登记 `ABPLifting`；
* 证明在 `ABPLifting` 下，任何非零 `F₂[t][Y]` 多项式都不能在 `(θ, Ω(θ))` 处取零，
  即 **`Ω(θ)` 的 `F₂[t][Y]` 意义下超越性**（通过与 `omegaSeries_transcendental` 矛盾）。

注意：`k̄`/`C∞` 尚未在库中形式化，故外部输入的系数环取 `F₂[t]`——这正是
“`Ω(θ)` 在 `F₂(θ)` 上代数 ⇒ 清分母得 `F₂[t][Y]` 关系”所需的实例，也是 ABP 定理
的一个特例（`F₂[t] ⊆ k̄[t]`）。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace Omega

open Filter Polynomial
open scoped Topology WithZeroTopology

/-! ## 系数提升与点值求值 -/

/-- 把 `F₂[t][Y]` 的多项式提升到 `k∞[t][Y]`（系数经 `F₂ → k∞` 嵌入）。 -/
noncomputable def abpLift (P : Polynomial (Polynomial (ZMod 2))) : Polynomial (Polynomial KInf) :=
  P.map (Polynomial.mapRingHom (algebraMap (ZMod 2) KInf))

/-- 提升保持零。 -/
@[simp]
theorem abpLift_zero : abpLift 0 = 0 := by
  simp [abpLift]

/-- 提升是单射（`F₂ → k∞` 单射）。 -/
theorem abpLift_injective : Function.Injective abpLift := by
  intro P Q h
  exact Polynomial.map_injective _
    (Polynomial.map_injective (algebraMap (ZMod 2) KInf)
      (RingHom.injective (algebraMap (ZMod 2) KInf))) h

/-- **点值求值**：`P(θ, Ω(θ))`。 -/
noncomputable def evalAtTheta (P : Polynomial (Polynomial KInf)) : KInf :=
  (P.eval (Polynomial.C omegaAtTheta)).eval thetaInf

/-! ## ABP 判据与点值超越性 -/

/-- **ABP 提升判据**（第一版外部数学输入，ABP 2004, Theorem 3.1.1 的 `F₂[t]` 实例）：
`F₂[t][Y]` 中的非零点值关系必为函数恒等式。 -/
def ABPLifting : Prop :=
  ∀ P : Polynomial (Polynomial (ZMod 2)), P ≠ 0 →
    evalAtTheta (abpLift P) = 0 → polySubst (abpLift P) omegaSeries = 0

/-- **点值超越性（条件）**：在 ABP 判据下，非零 `F₂[t][Y]` 多项式不能在
`(θ, Ω(θ))` 处取零。 -/
theorem value_transcendental_of_abp (hABP : ABPLifting) :
    ∀ P : Polynomial (Polynomial (ZMod 2)), P ≠ 0 → evalAtTheta (abpLift P) ≠ 0 := by
  intro P hP hzero
  have hfun : polySubst (abpLift P) omegaSeries = 0 := hABP P hP hzero
  have hlift : abpLift P = 0 := eq_zero_of_polySubst_eq_zero (abpLift P) hfun
  exact hP (abpLift_injective (by rw [hlift, abpLift_zero]))

/-- **点值关系为零当且仅当多项式为零**（在 ABP 判据下）。 -/
theorem value_eq_zero_iff_of_abp (hABP : ABPLifting)
    (P : Polynomial (Polynomial (ZMod 2))) :
    evalAtTheta (abpLift P) = 0 ↔ P = 0 := by
  constructor
  · intro h
    by_contra hP
    exact value_transcendental_of_abp hABP P hP h
  · rintro rfl
    simp [evalAtTheta, abpLift]

end Omega
end Positive
end FormalDerivativeSchanuel
