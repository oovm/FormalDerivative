import FormalDerivative.Algebra.FunctionFieldKaehlerMonogenic
import Mathlib.RingTheory.Conductor

/-!
# 极小多项式导数乘以 conductor 元素零化 Kähler 微分模

本文件把 Noether 不同定理的缺口精确定位到 conductor。设

* `A = F[X]`，`B = ringOfIntegers F K`，`O' = A[θ] = Algebra.adjoin F[X] {θ}`；
* `𝔠 = conductor F[X] θ`（`c ∈ 𝔠 ⟺ c * B ⊆ O'`，取 `1` 得 `c ∈ O'`）；
* `f = minpoly F[X] θ`。

`FunctionFieldKaehlerMonogenic.lean`（T10）在单原素情形（`conductor = ⊤`）证明
`f'(θ) • dθ ∈ B · dX`，从而不同理想 `(f'(θ))` 零化 `Ω[B⁄F]` 模去 `B · dX`。

去单原素后 `differentIdeal` 与 `(f'(θ))` 只差 conductor：对 `c ∈ 𝔠` 与任意 `b ∈ B`，

`(f'(θ) * c) • d b ∈ B · dX`。

证明路线：

1. `c ∈ O'`（`conductor_subset_adjoin`），`c * b ∈ O'`（`mem_conductor_iff`）；
2. 对 `x ∈ O'` 写成 `x = aeval θ p`，由 T10 链式法则 `kaehler_aeval_chain` 与
   `f'(θ) • dθ ∈ B · dX` 得 `f'(θ) • d x ∈ B · dX`；
3. Leibniz：`d (c * b) = c • d b + b • d c`，于是
   `f'(θ) • (c • d b) = f'(θ) • d(c b) − b • (f'(θ) • d c) ∈ B · dX`；
4. 由 `(f'(θ) * c) • d b = f'(θ) • (c • d b)` 收尾。

`conductor = ⊤` 时取 `c = 1` 即退回 T10 的零化结论（见文末
`kaehler_annihilates_of_conductor_eq_top`）。
-/

namespace FormalDerivative

open Polynomial FunctionField
open scoped Polynomial RatFunc nonZeroDivisors IntermediateField.algebraAdjoinAdjoin

noncomputable section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 800000
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

/-- **`f'(θ) • dθ ∈ B · dX`**（在单原素文件里已证，这里改写成直接用 `Submodule.span`
表述的版本，供本文件引用）。 -/
private theorem minpoly_deriv_smul_Dθ_mem (θ : ringOfIntegers F K) :
    Polynomial.aeval θ (minpoly F[X] θ).derivative •
        KaehlerDifferential.D F (ringOfIntegers F K) θ ∈
      Submodule.span (ringOfIntegers F K)
        {KaehlerDifferential.D F (ringOfIntegers F K)
          (algebraMap F[X] (ringOfIntegers F K) Polynomial.X)} := by
  classical
  have hz : Polynomial.aeval θ (minpoly F[X] θ) = 0 := minpoly.aeval F[X] θ
  have hzero : KaehlerDifferential.D F (ringOfIntegers F K)
      (Polynomial.aeval θ (minpoly F[X] θ)) = 0 := by
    rw [hz]; exact map_zero _
  have hchain := kaehler_aeval_chain F K θ (minpoly F[X] θ)
  rw [hchain] at hzero
  have hsplit : Polynomial.aeval θ (minpoly F[X] θ).derivative •
        KaehlerDifferential.D F (ringOfIntegers F K) θ =
      -(((minpoly F[X] θ).sum fun i a =>
            algebraMap F[X] (ringOfIntegers F K) a.derivative * θ ^ i) •
        KaehlerDifferential.D F (ringOfIntegers F K)
          (algebraMap F[X] (ringOfIntegers F K) Polynomial.X)) := by
    rw [eq_neg_iff_add_eq_zero]
    exact hzero
  rw [hsplit]
  exact Submodule.neg_mem _ (Submodule.smul_mem _ _
    (Submodule.subset_span (by simp)))

/-- **`f'(θ)` 零化 `O'` 中 `aeval θ p` 的微分**：`f'(θ) • d(aeval θ p) ∈ B · dX`。
由链式法则 `kaehler_aeval_chain` 与 `minpoly_deriv_smul_Dθ_mem` 直接得到。 -/
private theorem minpoly_deriv_smul_D_aeval_mem
    (θ : ringOfIntegers F K) (p : (F[X])[X]) :
    Polynomial.aeval θ (minpoly F[X] θ).derivative •
        KaehlerDifferential.D F (ringOfIntegers F K) (Polynomial.aeval θ p) ∈
      Submodule.span (ringOfIntegers F K)
        {KaehlerDifferential.D F (ringOfIntegers F K)
          (algebraMap F[X] (ringOfIntegers F K) Polynomial.X)} := by
  classical
  rw [kaehler_aeval_chain F K θ p]
  rw [smul_add (Polynomial.aeval θ (minpoly F[X] θ).derivative)
    (Polynomial.aeval θ p.derivative • KaehlerDifferential.D F (ringOfIntegers F K) θ)
    ((p.sum fun i a => algebraMap F[X] (ringOfIntegers F K) a.derivative * θ ^ i) •
      KaehlerDifferential.D F (ringOfIntegers F K)
        (algebraMap F[X] (ringOfIntegers F K) Polynomial.X))]
  refine Submodule.add_mem _ ?_ ?_
  · rw [smul_smul (Polynomial.aeval θ (minpoly F[X] θ).derivative)
      (Polynomial.aeval θ p.derivative)
      (KaehlerDifferential.D F (ringOfIntegers F K) θ)]
    rw [mul_comm (Polynomial.aeval θ (minpoly F[X] θ).derivative) (Polynomial.aeval θ p.derivative)]
    rw [← smul_smul (Polynomial.aeval θ p.derivative)
      (Polynomial.aeval θ (minpoly F[X] θ).derivative)
      (KaehlerDifferential.D F (ringOfIntegers F K) θ)]
    exact Submodule.smul_mem _ _ (minpoly_deriv_smul_Dθ_mem F K θ)
  · rw [smul_smul (Polynomial.aeval θ (minpoly F[X] θ).derivative)
      (p.sum fun i a => algebraMap F[X] (ringOfIntegers F K) a.derivative * θ ^ i)
      (KaehlerDifferential.D F (ringOfIntegers F K)
        (algebraMap F[X] (ringOfIntegers F K) Polynomial.X))]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

/-- **`f'(θ)` 零化 `O'` 上元素的微分**：对 `x ∈ O'`，`f'(θ) • d x ∈ B · dX`。 -/
private theorem minpoly_deriv_smul_D_mem_of_mem_adjoin
    (θ : ringOfIntegers F K) {x : ringOfIntegers F K}
    (hx : x ∈ (Algebra.adjoin F[X] {θ} : Subalgebra F[X] (ringOfIntegers F K))) :
    Polynomial.aeval θ (minpoly F[X] θ).derivative •
        KaehlerDifferential.D F (ringOfIntegers F K) x ∈
      Submodule.span (ringOfIntegers F K)
        {KaehlerDifferential.D F (ringOfIntegers F K)
          (algebraMap F[X] (ringOfIntegers F K) Polynomial.X)} := by
  classical
  rw [Algebra.adjoin_singleton_eq_range_aeval F[X] θ] at hx
  obtain ⟨p, hp⟩ := hx
  rw [← hp]
  exact minpoly_deriv_smul_D_aeval_mem F K θ p

/-- **conductor 元素乘以极小多项式导数零化 Kähler 微分模**：

对 `c ∈ conductor F[X] θ` 与任意 `b : B`，
`(f'(θ) * c) • d b ∈ B · dX`。

这是 Noether 不同定理缺口在 conductor 上的精确形式：`conductor = ⊤` 时
`c = 1` 即退回 T10 的单原素零化；一般情况下多出的正是 conductor 这一理想。 -/
theorem conductor_mul_minpoly_deriv_annihilates_kaehler
    (θ : ringOfIntegers F K) (c : ringOfIntegers F K)
    (hc : c ∈ conductor F[X] θ) (b : ringOfIntegers F K) :
    ((Polynomial.aeval θ (minpoly F[X] θ).derivative) * c) •
        KaehlerDifferential.D F (ringOfIntegers F K) b ∈
      Submodule.span (ringOfIntegers F K)
        {KaehlerDifferential.D F (ringOfIntegers F K)
          (algebraMap F[X] (ringOfIntegers F K) Polynomial.X)} := by
  classical
  -- `c * b ∈ O'` 且 `c ∈ O'`
  have hcb : c * b ∈ (Algebra.adjoin F[X] {θ} : Subalgebra F[X] (ringOfIntegers F K)) :=
    (mem_conductor_iff.mp hc) b
  have hcO : c ∈ (Algebra.adjoin F[X] {θ} : Subalgebra F[X] (ringOfIntegers F K)) :=
    conductor_subset_adjoin hc
  have h1 := minpoly_deriv_smul_D_mem_of_mem_adjoin F K θ hcb
  have h2 := minpoly_deriv_smul_D_mem_of_mem_adjoin F K θ hcO
  -- `(f'(θ) * c) • d b = f'(θ) • (c • d b)`
  rw [← smul_smul (Polynomial.aeval θ (minpoly F[X] θ).derivative) c
    (KaehlerDifferential.D F (ringOfIntegers F K) b)]
  -- Leibniz：`d (c * b) = c • d b + b • d c`
  have hleib : KaehlerDifferential.D F (ringOfIntegers F K) (c * b) =
      c • KaehlerDifferential.D F (ringOfIntegers F K) b +
        b • KaehlerDifferential.D F (ringOfIntegers F K) c :=
    (KaehlerDifferential.D F (ringOfIntegers F K)).leibniz c b
  -- 交换标量：`f'(θ) • (b • d c) = b • (f'(θ) • d c)`（用 `B` 的交换性，避免 `SMulCommClass`）
  have hcomm : Polynomial.aeval θ (minpoly F[X] θ).derivative •
      (b • KaehlerDifferential.D F (ringOfIntegers F K) c) =
      b • (Polynomial.aeval θ (minpoly F[X] θ).derivative •
        KaehlerDifferential.D F (ringOfIntegers F K) c) := by
    rw [smul_smul (Polynomial.aeval θ (minpoly F[X] θ).derivative) b
          (KaehlerDifferential.D F (ringOfIntegers F K) c),
        smul_smul b (Polynomial.aeval θ (minpoly F[X] θ).derivative)
          (KaehlerDifferential.D F (ringOfIntegers F K) c),
        mul_comm]
  have hkey : Polynomial.aeval θ (minpoly F[X] θ).derivative •
      (c • KaehlerDifferential.D F (ringOfIntegers F K) b) =
      Polynomial.aeval θ (minpoly F[X] θ).derivative •
        KaehlerDifferential.D F (ringOfIntegers F K) (c * b) -
      b • (Polynomial.aeval θ (minpoly F[X] θ).derivative •
        KaehlerDifferential.D F (ringOfIntegers F K) c) := by
    rw [hleib]
    rw [smul_add (Polynomial.aeval θ (minpoly F[X] θ).derivative)
      (c • KaehlerDifferential.D F (ringOfIntegers F K) b)
      (b • KaehlerDifferential.D F (ringOfIntegers F K) c)]
    rw [hcomm]
    abel
  rw [hkey]
  exact Submodule.sub_mem _ h1 (Submodule.smul_mem _ b h2)

/-- **`∀ c ∈ conductor` 版本**：对固定 `b : B`，conductor 中的每个 `c` 都给出
`(f'(θ) * c) • d b ∈ B · dX`。 -/
theorem forall_conductor_mul_minpoly_deriv_annihilates_kaehler
    (θ : ringOfIntegers F K) (b : ringOfIntegers F K) :
    ∀ c ∈ conductor F[X] θ,
      ((Polynomial.aeval θ (minpoly F[X] θ).derivative) * c) •
          KaehlerDifferential.D F (ringOfIntegers F K) b ∈
        Submodule.span (ringOfIntegers F K)
          {KaehlerDifferential.D F (ringOfIntegers F K)
            (algebraMap F[X] (ringOfIntegers F K) Polynomial.X)} :=
  fun c hc => conductor_mul_minpoly_deriv_annihilates_kaehler F K θ c hc b

/-- **单原素退回**：当 `conductor = ⊤` 时，`differentIdeal = (f'(θ))`，把
`δ = γ · f'(θ)` 写成 `f'(θ) * γ` 后由 `conductor_mul_minpoly_deriv_annihilates_kaehler`
（取 `c = γ`）即得不同理想零化 `Ω[B⁄F]` 模去 `B · dX`，与 T10
`kaehler_annihilates_of_monogenic` 一致。 -/
theorem kaehler_annihilates_of_conductor_eq_top
    (θ : ringOfIntegers F K)
    (hcond : conductor F[X] θ = ⊤)
    (hmono : Algebra.adjoin F⟮X⟯ {(θ : K)} = ⊤) :
    ∀ (δ : ringOfIntegers F K), δ ∈ differentIdeal F[X] (ringOfIntegers F K) →
      ∀ b : ringOfIntegers F K,
        δ • KaehlerDifferential.D F (ringOfIntegers F K) b ∈
          Submodule.span (ringOfIntegers F K)
            { KaehlerDifferential.D F (ringOfIntegers F K)
                (algebraMap F[X] (ringOfIntegers F K) Polynomial.X) } := by
  classical
  intro δ hδ b
  have hmon : (Algebra.adjoin F[X] {θ} : Subalgebra F[X] (ringOfIntegers F K)) = ⊤ :=
    adjoin_eq_top_of_conductor_eq_top hcond
  have hdiff : differentIdeal F[X] (ringOfIntegers F K) =
      Ideal.span {Polynomial.aeval θ (minpoly F[X] θ).derivative} :=
    differentIdeal_eq_span_minpoly_deriv F K θ hmon hmono
  have hδ' : δ ∈ Ideal.span {Polynomial.aeval θ (minpoly F[X] θ).derivative} := by
    rw [← hdiff]
    exact hδ
  obtain ⟨γ, hγ⟩ := Ideal.mem_span_singleton'.mp hδ'
  rw [← hγ, mul_comm γ (Polynomial.aeval θ (minpoly F[X] θ).derivative)]
  exact conductor_mul_minpoly_deriv_annihilates_kaehler F K θ γ
    (by rw [hcond]; exact Submodule.mem_top) b

end

end FormalDerivative
