import FormalDerivativeRiemann.KummerGeneralAllQ
import FormalDerivativeRiemann.KummerAQBaseChangeCore

set_option maxHeartbeats 2000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Kummer 零点的常域提升（逻辑块 S98）
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial Finset MulChar
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- 非负实数的自然数次幂单射。 -/
theorem eq_of_pow_eq_pow_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    {N : ℕ} (hN : 0 < N) (h : x ^ N = y ^ N) : x = y :=
  (pow_left_inj₀ hx hy hN.ne').mp h

/-- 已知扩域 RH 时，底域零点模长下降。 -/
theorem normSq_eq_of_base_change_zero {N : ℕ} [NeZero N] (K : Type*) [Field K] [Fintype K]
    [DecidableEq K] [Algebra F K] {u : ℂ}
    (hcardK : Fintype.card K = Fintype.card F ^ N)
    (hRH : ‖u ^ N‖ ^ 2 = (Fintype.card K : ℝ)⁻¹) :
    ‖u‖ ^ 2 = (Fintype.card F : ℝ)⁻¹ := by
  have hcard : (Fintype.card K : ℝ) = (Fintype.card F : ℝ) ^ N := by
    rw [hcardK, Nat.cast_pow]
  rw [hcard, norm_pow] at hRH
  have hqpos : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hpow : (‖u‖ ^ 2) ^ N = ((Fintype.card F : ℝ)⁻¹) ^ N := by
    have hcomm : (‖u‖ ^ N) ^ 2 = (‖u‖ ^ 2) ^ N := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm N 2]
    rw [← hcomm, hRH, inv_pow]
  exact eq_of_pow_eq_pow_nonneg (sq_nonneg ‖u‖) (by positivity)
    (NeZero.pos N) hpow

/-- **经常域扩域提升的 L 因子零点模长**。 -/
theorem LpolyGenR_root_normSq_of_base_change_RH
    {m d N : ℕ} {D : F[X]}
    (p : ℕ) [Fact p.Prime] [CharP F p] [NeZero N]
    (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Algebra F K] [CharP K p]
    (hcardK : Fintype.card K = Fintype.card F ^ N)
    (hDmonic : D.Monic) (hD : D.natDegree = d)
    (hd1 : 1 ≤ d) (hco : Nat.Coprime m d)
    {φ : Xm F m} (hφ1 : φ ≠ 1) {ψ : Xm K m}
    (hψ1 : ψ ≠ 1) (hψm : ψ.1 ^ m = 1)
    (hBQ : ∀ j : ℕ, BQ (kummerRes ψ.1 (D.map (algebraMap F K))) (j + 1)
      = BQ (kummerRes φ.1 D) (N * (j + 1)))
    (hRH : ∀ {v : ℂ}, (LpolyGenR ψ (D.map (algebraMap F K)) d).eval v = 0 →
      ‖v‖ ^ 2 = (Fintype.card K : ℝ)⁻¹)
    {u : ℂ} (hu : (LpolyGenR φ D d).eval u = 0) :
    ‖u‖ ^ 2 = (Fintype.card F : ℝ)⁻¹ := by
  classical
  have hφ1val : φ.1 ≠ 1 := fun h => hφ1 (Subtype.ext h)
  have hφm : φ.1 ^ m = 1 := by simpa [kummerSubgroup] using φ.2
  have hDKmonic : (D.map (algebraMap F K)).Monic := hDmonic.map _
  have hDKdeg : (D.map (algebraMap F K)).natDegree = d := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap F K).injective, hD]
  have hvan : ∀ n : ℕ, d ≤ n → AQ (kummerRes φ.1 D) n = 0 :=
    fun n hn => AQ_eq_zero_of_monic_of_coprime hφm hφ1val hco hDmonic hD hd1 hn
  have hvanK : ∀ n : ℕ, d ≤ n →
      AQ (kummerRes ψ.1 (D.map (algebraMap F K))) n = 0 :=
    fun n hn => AQ_eq_zero_of_monic_of_coprime hψm
      (fun h => hψ1 (Subtype.ext h)) hco hDKmonic hDKdeg hd1 hn
  have hzero : (LpolyGenR ψ (D.map (algebraMap F K)) d).eval (u ^ N) = 0 :=
    LpolyGenR_eval_pow_eq_zero_of_base_change K hDmonic hD hd1 hBQ hvan hvanK hu
  exact normSq_eq_of_base_change_zero K hcardK (hRH hzero)

end Kummer
end FormalDerivativeRiemann
