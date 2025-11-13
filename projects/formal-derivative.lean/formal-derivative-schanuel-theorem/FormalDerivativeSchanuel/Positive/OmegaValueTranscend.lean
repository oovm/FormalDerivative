import FormalDerivativeSchanuel.Positive.OmegaABP
import Mathlib.RingTheory.Algebraic.Defs

/-!
# `Ω(θ)` 在 `F₂[θ]` 上的超越性（25 号 · 第 4 步·专门化，q = 2）

把 ABP 判据给出的 `F₂[t][Y]` 点值超越性提升为
`Transcendental ↥(Algebra.adjoin (ZMod 2) {θ}) (Ω(θ))`：

* **自然性**：`(abpLift P)(θ, Ω(θ)) = Σ_i (aeval θ (P.coeff i))·Ω(θ)^i`，
  即提升后在点值处的求值等于把系数经 `aeval θ` 送到 `k∞` 后的求值；
* 若 `p ∈ (F₂[θ])[Y]` 非零且 `p(Ω(θ)) = 0`，把每个系数 `p.coeff i` 写成
  `aeval θ (q i)`，令 `P = Σ_i C (q i)·Y^i`。则 `P ≠ 0`（否则 `p = 0`），
  且 `(abpLift P)(θ,Ω(θ)) = Σ_i (p.coeff i)(Ω(θ))^i = aeval_{Ω(θ)} p = 0`，
  与 ABP 判据矛盾。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace Omega

open Filter Polynomial
open scoped Topology WithZeroTopology

/-- `mapRingHom` 与 `Polynomial.map` 的应用一致。 -/
theorem mapRingHom_apply_eq (q : Polynomial (ZMod 2)) :
    (Polynomial.mapRingHom (algebraMap (ZMod 2) KInf)) q
      = q.map (algebraMap (ZMod 2) KInf) := rfl

/-! ## 提升与点值求值的自然性 -/

/-- **单项式自然性**：`(C q · Y^i)(θ, Ω(θ)) = (aeval θ q)·Ω(θ)^i`。 -/
theorem evalAtTheta_abpLift_C_mul_X_pow (q : Polynomial (ZMod 2)) (i : ℕ) :
    evalAtTheta (abpLift (Polynomial.C q * Polynomial.X ^ i))
      = Polynomial.aeval thetaInf q * omegaAtTheta ^ i := by
  unfold evalAtTheta abpLift
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    mapRingHom_apply_eq, Polynomial.eval_map, ← Polynomial.aeval_def]

/-- **自然性**：`(abpLift P)(θ, Ω(θ)) = Σ_i (aeval θ (P.coeff i))·Ω(θ)^i`。 -/
theorem evalAtTheta_abpLift (P : Polynomial (Polynomial (ZMod 2))) :
    evalAtTheta (abpLift P)
      = ∑ i ∈ P.support, Polynomial.aeval thetaInf (P.coeff i) * omegaAtTheta ^ i := by
  conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow P]
  have hmap : abpLift (∑ i ∈ P.support, Polynomial.C (P.coeff i) * Polynomial.X ^ i)
      = ∑ i ∈ P.support, abpLift (Polynomial.C (P.coeff i) * Polynomial.X ^ i) := by
    simp only [abpLift]
    rw [Polynomial.map_sum]
  rw [hmap]
  unfold evalAtTheta
  rw [Polynomial.eval_finsetSum, Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun i _ => evalAtTheta_abpLift_C_mul_X_pow (P.coeff i) i

/-! ## 超越性提升 -/

/-- **`Ω(θ)` 在 `F₂[θ]` 上超越**（在 ABP 判据下）。 -/
theorem omegaAtTheta_transcendental_of_abp (hABP : ABPLifting) :
    Transcendental ↥(Algebra.adjoin (ZMod 2) {thetaInf}) omegaAtTheta := by
  rw [transcendental_iff]
  intro p hzero
  by_contra hp0
  classical
  -- 每个系数都是 `aeval θ` 的像
  have hmem : ∀ i : ℕ, ∃ q : Polynomial (ZMod 2),
      Polynomial.aeval thetaInf q
        = ((p.coeff i : ↥(Algebra.adjoin (ZMod 2) {thetaInf})) : KInf) := by
    intro i
    have h : ((p.coeff i : ↥(Algebra.adjoin (ZMod 2) {thetaInf})) : KInf)
        ∈ (Polynomial.aeval (R := ZMod 2) (A := KInf) thetaInf).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval (R := ZMod 2) (x := thetaInf)]
      exact (p.coeff i).property
    exact h
  let q : ℕ → Polynomial (ZMod 2) := fun i => Classical.choose (hmem i)
  have hq : ∀ i, Polynomial.aeval thetaInf (q i)
      = ((p.coeff i : ↥(Algebra.adjoin (ZMod 2) {thetaInf})) : KInf) :=
    fun i => Classical.choose_spec (hmem i)
  let P : Polynomial (Polynomial (ZMod 2)) :=
    ∑ i ∈ p.support, Polynomial.C (q i) * Polynomial.X ^ i
  -- 系数刻画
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
  -- 支撑相同
  have hPsupp : P.support = p.support := by
    ext i
    rw [Polynomial.mem_support_iff, Polynomial.mem_support_iff, hcoeffP i]
    by_cases hi : i ∈ p.support
    · have hqi : q i ≠ 0 := by
        intro h0
        have h1 : ((p.coeff i : ↥(Algebra.adjoin (ZMod 2) {thetaInf})) : KInf) = 0 := by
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
  -- 点值求值为零
  have hval : evalAtTheta (abpLift P) = 0 := by
    rw [evalAtTheta_abpLift, hPsupp]
    rw [show (∑ i ∈ p.support, Polynomial.aeval thetaInf (P.coeff i) * omegaAtTheta ^ i)
        = ∑ i ∈ p.support, Polynomial.aeval thetaInf (q i) * omegaAtTheta ^ i from
      Finset.sum_congr rfl fun i hi => by rw [hcoeffP i, if_pos hi]]
    have hterm : ∀ i ∈ p.support,
        Polynomial.aeval thetaInf (q i) * omegaAtTheta ^ i
          = ((p.coeff i : ↥(Algebra.adjoin (ZMod 2) {thetaInf})) : KInf)
            * omegaAtTheta ^ i := by
      intro i _
      rw [hq i]
    rw [Finset.sum_congr rfl hterm]
    -- 与 `aeval Ω p = 0` 相连接（`eval₂` 展开就是支撑上的和）
    have hzero' : ∑ i ∈ p.support,
        ((p.coeff i : ↥(Algebra.adjoin (ZMod 2) {thetaInf})) : KInf)
          * omegaAtTheta ^ i = 0 := by
      have h := hzero
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def] at h
      simpa using h
    exact hzero'
  exact value_transcendental_of_abp hABP P hP hval

end Omega
end Positive
end FormalDerivativeSchanuel
