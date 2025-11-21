import FormalDerivativeSchanuel.Positive.OmegaABPGen
import Mathlib.RingTheory.Algebraic.Defs

/-!
# 一般有限域上 `Ω(θ)` 在 `F[θ]` 上的超越性（25 号 · 第 4 步·专门化）

把 ABP 判据给出的 `F[t][Y]` 点值超越性提升为
`Transcendental ↥(Algebra.adjoin F {θ}) (Ω(θ))`：

* **自然性**：`(abpLiftG P)(θ, Ω(θ)) = Σ_i (aeval θ (P.coeff i))·Ω(θ)^i`；
* 若 `p ∈ (F[θ])[Y]` 非零且 `p(Ω(θ)) = 0`，把每个系数写成 `aeval θ (q i)`，
  令 `P = Σ_i C (q i)·Y^i`，则 `P ≠ 0` 且 `(abpLiftG P)(θ,Ω(θ)) = aeval_{Ω(θ)} p = 0`，
  与 ABP 判据矛盾。

这是 q=2 版 `Positive.OmegaValueTranscend` 的一般化。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace OmegaGen

open Filter Polynomial
open scoped Topology WithZeroTopology

variable (F : Type*) [Field F] [Fintype F]

/-- `mapRingHom` 与 `Polynomial.map` 的应用一致。 -/
theorem mapRingHom_apply_eqG (q : Polynomial F) :
    (Polynomial.mapRingHom (algebraMap F (LaurentSeries F))) q
      = q.map (algebraMap F (LaurentSeries F)) := rfl

/-! ## 提升与点值求值的自然性 -/

/-- **单项式自然性**：`(C q · Y^i)(θ, Ω(θ)) = (aeval θ q)·Ω(θ)^i`。 -/
theorem evalAtThetaG_abpLiftG_C_mul_X_pow (q : Polynomial F) (i : ℕ) :
    evalAtThetaG F (abpLiftG F (Polynomial.C q * Polynomial.X ^ i))
      = Polynomial.aeval (thetaG F) q * (omegaAtThetaG F) ^ i := by
  unfold evalAtThetaG abpLiftG
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    mapRingHom_apply_eqG, Polynomial.eval_map, ← Polynomial.aeval_def]

/-- **自然性**：`(abpLiftG P)(θ, Ω(θ)) = Σ_i (aeval θ (P.coeff i))·Ω(θ)^i`。 -/
theorem evalAtThetaG_abpLiftG (P : Polynomial (Polynomial F)) :
    evalAtThetaG F (abpLiftG F P)
      = ∑ i ∈ P.support,
          Polynomial.aeval (thetaG F) (P.coeff i) * (omegaAtThetaG F) ^ i := by
  conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow P]
  have hmap : abpLiftG F (∑ i ∈ P.support, Polynomial.C (P.coeff i) * Polynomial.X ^ i)
      = ∑ i ∈ P.support,
          abpLiftG F (Polynomial.C (P.coeff i) * Polynomial.X ^ i) := by
    simp only [abpLiftG]
    rw [Polynomial.map_sum]
  rw [hmap]
  unfold evalAtThetaG
  rw [Polynomial.eval_finsetSum, Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun i _ => evalAtThetaG_abpLiftG_C_mul_X_pow F (P.coeff i) i

/-! ## 超越性提升 -/

/-- **`Ω(θ)` 在 `F[θ]` 上超越**（在 ABP 判据下）。 -/
theorem omegaAtThetaG_transcendental_of_abpG (hABP : ABPLiftingG F) :
    Transcendental ↥(Algebra.adjoin F {thetaG F}) (omegaAtThetaG F) := by
  rw [transcendental_iff]
  intro p hzero
  by_contra hp0
  classical
  have hmem : ∀ i : ℕ, ∃ q : Polynomial F,
      Polynomial.aeval (thetaG F) q
        = ((p.coeff i : ↥(Algebra.adjoin F {thetaG F})) : LaurentSeries F) := by
    intro i
    have h : ((p.coeff i : ↥(Algebra.adjoin F {thetaG F})) : LaurentSeries F)
        ∈ (Polynomial.aeval (R := F) (A := LaurentSeries F) (thetaG F)).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval (R := F) (x := thetaG F)]
      exact (p.coeff i).property
    exact h
  let q : ℕ → Polynomial F := fun i => Classical.choose (hmem i)
  have hq : ∀ i, Polynomial.aeval (thetaG F) (q i)
      = ((p.coeff i : ↥(Algebra.adjoin F {thetaG F})) : LaurentSeries F) :=
    fun i => Classical.choose_spec (hmem i)
  let P : Polynomial (Polynomial F) :=
    ∑ i ∈ p.support, Polynomial.C (q i) * Polynomial.X ^ i
  have hcoeffP : ∀ i, P.coeff i = if i ∈ p.support then q i else 0 := by
    intro i
    have hPdef : P = ∑ j ∈ p.support, Polynomial.C (q j) * Polynomial.X ^ j := rfl
    rw [hPdef, Polynomial.finsetSum_coeff]
    by_cases hi : i ∈ p.support
    · rw [if_pos hi]
      refine (Finset.sum_eq_single i ?_ ?_).trans ?_
      · intro j _ hji
        rw [Polynomial.coeff_C_mul_X_pow, if_neg]
        exact fun h => hji h.symm
      · intro hi'
        exact absurd hi hi'
      · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl]
    · rw [if_neg hi]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Polynomial.coeff_C_mul_X_pow, if_neg]
      exact fun h => hi (h ▸ hj)
  have hPsupp : P.support = p.support := by
    ext i
    rw [Polynomial.mem_support_iff, Polynomial.mem_support_iff, hcoeffP i]
    by_cases hi : i ∈ p.support
    · have hqi : q i ≠ 0 := by
        intro h0
        have h1 : ((p.coeff i : ↥(Algebra.adjoin F {thetaG F})) : LaurentSeries F) = 0 := by
          rw [← hq i, h0]
          simp
        exact (Polynomial.mem_support_iff.mp hi) (Subtype.coe_injective h1)
      rw [if_pos hi]
      exact ⟨fun _ => Polynomial.mem_support_iff.mp hi, fun _ => hqi⟩
    · rw [if_neg hi]
      have hci : p.coeff i = 0 := by
        by_contra hc
        exact hi (Polynomial.mem_support_iff.mpr hc)
      rw [hci]
      simp
  have hP : P ≠ 0 := by
    intro hP0
    have hsupp : P.support = ∅ := by
      rw [hP0]
      exact Polynomial.support_zero
    rw [hPsupp] at hsupp
    have hne : p.support.Nonempty := Polynomial.support_nonempty.mpr hp0
    rw [hsupp] at hne
    exact Finset.not_nonempty_empty hne
  have hval : evalAtThetaG F (abpLiftG F P) = 0 := by
    rw [evalAtThetaG_abpLiftG, hPsupp]
    rw [show (∑ i ∈ p.support,
          Polynomial.aeval (thetaG F) (P.coeff i) * (omegaAtThetaG F) ^ i)
        = ∑ i ∈ p.support,
          Polynomial.aeval (thetaG F) (q i) * (omegaAtThetaG F) ^ i from
      Finset.sum_congr rfl fun i hi => by rw [hcoeffP i, if_pos hi]]
    have hterm : ∀ i ∈ p.support,
        Polynomial.aeval (thetaG F) (q i) * (omegaAtThetaG F) ^ i
          = ((p.coeff i : ↥(Algebra.adjoin F {thetaG F})) : LaurentSeries F)
            * (omegaAtThetaG F) ^ i := by
      intro i _
      rw [hq i]
    rw [Finset.sum_congr rfl hterm]
    have hzero' : ∑ i ∈ p.support,
        ((p.coeff i : ↥(Algebra.adjoin F {thetaG F})) : LaurentSeries F)
          * (omegaAtThetaG F) ^ i = 0 := by
      have h := hzero
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def] at h
      simpa using h
    exact hzero'
  exact value_transcendentalG_of_abp F hABP P hP hval

end OmegaGen
end Positive
end FormalDerivativeSchanuel
