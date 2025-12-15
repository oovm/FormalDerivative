import FormalDerivative.Algebra.FunctionFieldKaehlerTrace
import FormalDerivative.Algebra.FunctionFieldMonogenicLocal
import Mathlib.RingTheory.Kaehler.Polynomial

/-!
# 单原素情形的 Kähler 微分零化

本文件证明 `FunctionFieldKaehlerTrace.lean` 中核心假设 `hann` 在单原素情形成立：

不同理想 `𝔇 = differentIdeal F[X] O_K` 零化 `Ω[O_K⁄F]` 模去 `O_K · dX`。

设 `θ` 是整本原元，`O_K = F[X][θ]`，`f = minpoly F[X] θ`。路线：

1. **系数链式法则**：对 `a ∈ F[X]`，
   `D (algebraMap a) = (algebraMap a') • dX`；
2. **链式法则**：对 `p ∈ (F[X])[T]`，
   `D (aeval θ p) = (aeval θ p') • dθ + (Σᵢ aᵢ'(θ) θⁱ) • dX`；
3. 由 `f(θ) = 0` 得 `f'(θ) • dθ ∈ O_K · dX`；
4. 对 `b = aeval θ p`：`f'(θ) • Db ∈ O_K · dX`；
5. 对 `δ ∈ 𝔇 = (f'(θ))`：`δ = γ · f'(θ)`，故 `δ • Db = γ • (f'(θ) • Db) ∈ O_K · dX`。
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

/-- **系数链式法则**：`D (algebraMap a) = (algebraMap a') • dX`。 -/
theorem kaehler_D_algebraMap (a : F[X]) :
    KaehlerDifferential.D F (ringOfIntegers F K) (algebraMap F[X] (ringOfIntegers F K) a) =
      (algebraMap F[X] (ringOfIntegers F K) a.derivative) •
        KaehlerDifferential.D F (ringOfIntegers F K)
          (algebraMap F[X] (ringOfIntegers F K) Polynomial.X) := by
  haveI : IsScalarTower F F[X] (ringOfIntegers F K) :=
    IsScalarTower.of_algebraMap_eq fun c => rfl
  have h := KaehlerDifferential.map_D F F F[X] (ringOfIntegers F K) a
  rw [← h, KaehlerDifferential.polynomial_D_apply, map_smul,
    KaehlerDifferential.map_D]
  exact (algebraMap_smul (A := ringOfIntegers F K) (r := a.derivative)
    (m := KaehlerDifferential.D F (ringOfIntegers F K)
      (algebraMap F[X] (ringOfIntegers F K) Polynomial.X))).symm

/-- **链式法则**：对 `p ∈ (F[X])[T]`，
`D (aeval θ p) = (aeval θ p') • dθ + (Σᵢ aᵢ'(θ) θⁱ) • dX`。 -/
theorem kaehler_aeval_chain (θ : ringOfIntegers F K) (p : (F[X])[X]) :
    KaehlerDifferential.D F (ringOfIntegers F K) (Polynomial.aeval θ p) =
      Polynomial.aeval θ p.derivative • KaehlerDifferential.D F (ringOfIntegers F K) θ +
        (p.sum fun i a => algebraMap F[X] (ringOfIntegers F K) a.derivative * θ ^ i) •
          KaehlerDifferential.D F (ringOfIntegers F K)
            (algebraMap F[X] (ringOfIntegers F K) Polynomial.X) := by
  classical
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
      rw [Polynomial.aeval_add, map_add, ihp, ihq, Polynomial.derivative_add,
        Polynomial.aeval_add]
      have hsum : (p + q).sum
            (fun i a => algebraMap F[X] (ringOfIntegers F K) a.derivative * θ ^ i) =
          p.sum (fun i a => algebraMap F[X] (ringOfIntegers F K) a.derivative * θ ^ i) +
            q.sum (fun i a => algebraMap F[X] (ringOfIntegers F K) a.derivative * θ ^ i) :=
        Polynomial.sum_add_index p q _ (fun i => by simp) fun b b₁ b₂ => by
          rw [Polynomial.derivative_add, map_add, add_mul]
      rw [hsum]
      rw [add_smul (Polynomial.aeval θ p.derivative) (Polynomial.aeval θ q.derivative)
        (KaehlerDifferential.D F (ringOfIntegers F K) θ)]
      rw [add_smul
        (p.sum fun i a => algebraMap F[X] (ringOfIntegers F K) a.derivative * θ ^ i)
        (q.sum fun i a => algebraMap F[X] (ringOfIntegers F K) a.derivative * θ ^ i)
        (KaehlerDifferential.D F (ringOfIntegers F K)
          (algebraMap F[X] (ringOfIntegers F K) Polynomial.X))]
      abel
  | monomial n a =>
      rw [Polynomial.aeval_monomial, Derivation.leibniz, Derivation.leibniz_pow,
        kaehler_D_algebraMap]
      rw [Polynomial.derivative_monomial, Polynomial.aeval_monomial,
        Polynomial.sum_monomial_index a _ (by simp)]
      rw [← Nat.cast_smul_eq_nsmul (ringOfIntegers F K) n
        (θ ^ (n - 1) • KaehlerDifferential.D F (ringOfIntegers F K) θ)]
      rw [smul_smul (algebraMap F[X] (ringOfIntegers F K) a) (n : ringOfIntegers F K)
        (θ ^ (n - 1) • KaehlerDifferential.D F (ringOfIntegers F K) θ)]
      rw [smul_smul (algebraMap F[X] (ringOfIntegers F K) a * (n : ringOfIntegers F K))
        (θ ^ (n - 1)) (KaehlerDifferential.D F (ringOfIntegers F K) θ)]
      rw [smul_smul (θ ^ n) (algebraMap F[X] (ringOfIntegers F K) a.derivative)
        (KaehlerDifferential.D F (ringOfIntegers F K)
          (algebraMap F[X] (ringOfIntegers F K) Polynomial.X))]
      rw [mul_comm (θ ^ n) (algebraMap F[X] (ringOfIntegers F K) a.derivative)]
      congr 1
      rw [map_mul, map_natCast]

/-- `S = O_K · dX` 作为 `Ω[O_K⁄F]` 的子模。 -/
private def kaehlerSpan : Submodule (ringOfIntegers F K)
    (KaehlerDifferential F (ringOfIntegers F K)) :=
  Submodule.span (ringOfIntegers F K)
    {KaehlerDifferential.D F (ringOfIntegers F K)
      (algebraMap F[X] (ringOfIntegers F K) Polynomial.X)}

/-- **`f'(θ) · dθ ∈ O_K · dX`**：由 `f(θ) = 0` 与链式法则得到。 -/
theorem kaehler_minpoly_deriv_smul_Dθ_mem (θ : ringOfIntegers F K) :
    Polynomial.aeval θ (minpoly F[X] θ).derivative •
      KaehlerDifferential.D F (ringOfIntegers F K) θ ∈
      kaehlerSpan F K := by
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
  refine (kaehlerSpan F K).neg_mem ?_
  exact (kaehlerSpan F K).smul_mem _
    (Submodule.subset_span (by simp))

/-- **单原素情形：不同理想零化 `Ω[O_K⁄F]` 模去 `O_K · dX`**。 -/
theorem kaehler_annihilates_of_monogenic
    (θ : ringOfIntegers F K)
    (hmon : (Algebra.adjoin F[X] {θ} : Subalgebra F[X] (ringOfIntegers F K)) = ⊤)
    (hmono : Algebra.adjoin F⟮X⟯ {(θ : K)} = ⊤) :
    ∀ (δ : ringOfIntegers F K), δ ∈ differentIdeal F[X] (ringOfIntegers F K) →
      ∀ b : ringOfIntegers F K,
        δ • KaehlerDifferential.D F (ringOfIntegers F K) b ∈
          Submodule.span (ringOfIntegers F K)
            { KaehlerDifferential.D F (ringOfIntegers F K)
                (algebraMap F[X] (ringOfIntegers F K) Polynomial.X) } := by
  classical
  intro δ hδ b
  -- 由 `hmon` 把 `b` 写成 `aeval θ p`
  have hb : ∃ p : (F[X])[X], Polynomial.aeval θ p = b := by
    have hz : b ∈ (Algebra.adjoin F[X] {θ} : Subalgebra F[X] (ringOfIntegers F K)) := by
      rw [hmon]; simp
    rw [Algebra.adjoin_singleton_eq_range_aeval F[X] θ] at hz
    obtain ⟨p, hp⟩ := hz
    exact ⟨p, hp⟩
  obtain ⟨p, rfl⟩ := hb
  set r : ringOfIntegers F K := Polynomial.aeval θ (minpoly F[X] θ).derivative with hr
  have hdiff : differentIdeal F[X] (ringOfIntegers F K) = Ideal.span {r} := by
    rw [hr]
    exact differentIdeal_eq_span_minpoly_deriv F K θ hmon hmono
  have hkey : r • KaehlerDifferential.D F (ringOfIntegers F K) θ ∈ kaehlerSpan F K := by
    rw [hr]
    exact kaehler_minpoly_deriv_smul_Dθ_mem F K θ
  -- `r • D (aeval θ p) ∈ O_K · dX`
  have hbD : r • KaehlerDifferential.D F (ringOfIntegers F K) (Polynomial.aeval θ p) ∈
      kaehlerSpan F K := by
    rw [kaehler_aeval_chain F K θ p]
    rw [smul_add r
      (Polynomial.aeval θ p.derivative •
        KaehlerDifferential.D F (ringOfIntegers F K) θ)
      ((p.sum fun i a => algebraMap F[X] (ringOfIntegers F K) a.derivative * θ ^ i) •
        KaehlerDifferential.D F (ringOfIntegers F K)
          (algebraMap F[X] (ringOfIntegers F K) Polynomial.X))]
    refine (kaehlerSpan F K).add_mem ?_ ?_
    · rw [smul_smul r (Polynomial.aeval θ p.derivative)
        (KaehlerDifferential.D F (ringOfIntegers F K) θ)]
      rw [mul_comm r (Polynomial.aeval θ p.derivative)]
      rw [← smul_smul (Polynomial.aeval θ p.derivative) r
        (KaehlerDifferential.D F (ringOfIntegers F K) θ)]
      exact (kaehlerSpan F K).smul_mem _ hkey
    · rw [smul_smul r
        (p.sum fun i a => algebraMap F[X] (ringOfIntegers F K) a.derivative * θ ^ i)
        (KaehlerDifferential.D F (ringOfIntegers F K)
          (algebraMap F[X] (ringOfIntegers F K) Polynomial.X))]
      exact (kaehlerSpan F K).smul_mem _
        (Submodule.subset_span (by simp))
  -- `δ ∈ (r)`，写作 `δ = γ * r`
  have hδ' : δ ∈ Ideal.span {r} := by
    rw [← hdiff]
    exact hδ
  obtain ⟨γ, hγ⟩ := Ideal.mem_span_singleton'.mp hδ'
  rw [← hγ]
  rw [mul_smul γ r (KaehlerDifferential.D F (ringOfIntegers F K) (Polynomial.aeval θ p))]
  exact (kaehlerSpan F K).smul_mem γ hbD

/-- **单原素情形的迹积分性**：把 `kaehler_annihilates_of_monogenic` 代入
`trace_integral_of_kaehler_annihilates`。 -/
theorem trace_integral_of_monogenic
    (θ : ringOfIntegers F K)
    (hmon : (Algebra.adjoin F[X] {θ} : Subalgebra F[X] (ringOfIntegers F K)) = ⊤)
    (hmono : Algebra.adjoin F⟮X⟯ {(θ : K)} = ⊤)
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative) :
    ∀ z b : ringOfIntegers F K,
      Algebra.trace F⟮X⟯ K (D (z : K) * (b : K)) ∈ (algebraMap F[X] F⟮X⟯).range :=
  trace_integral_of_kaehler_annihilates F K D hD hDmap
    (kaehler_annihilates_of_monogenic F K θ hmon hmono)

end

end FormalDerivative
