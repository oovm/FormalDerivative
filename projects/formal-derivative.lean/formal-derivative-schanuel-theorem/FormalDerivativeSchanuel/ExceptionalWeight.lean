import FormalDerivativeSchanuel.GraphRecovery
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Basic

/-!
# Algebraic weights at a real exponential argument

The arithmetic restriction on pairs of weights is an explicit hypothesis.
The conjugation and branch arguments below are independent of its proof.
-/

noncomputable section

namespace FormalDerivativeSchanuel.ExceptionalWeight

open Complex
open scoped ComplexConjugate

abbrev base (t : ℂ) := Algebra.adjoin ℚ ({t} : Set ℂ)

/-- Any two exceptional algebraic weights are rationally proportional.
The restriction is only imposed when the first weight is nonzero. -/
def OneLine (t : ℂ) : Prop :=
  ∀ a b : ℂ, IsAlgebraic ℚ a → IsAlgebraic ℚ b → a ≠ 0 →
    IsAlgebraic (base t) (exp (a * t)) → IsAlgebraic (base t) (exp (b * t)) →
      ∃ q : ℚ, b = q * a

variable {t a θ u γ : ℂ}

private theorem conj_fixed (ht : conj t = t) {z : ℂ} (hz : z ∈ base t) :
    conj z = z := by
  induction hz using Algebra.adjoin_induction with
  | mem z h => rw [Set.mem_singleton_iff.mp h, ht]
  | algebraMap r => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

private theorem conj_alg (ht : conj t = t) {z : ℂ} (hz : IsAlgebraic (base t) z) :
    IsAlgebraic (base t) (conj z) := by
  let f : ℂ →ₐ[base t] ℂ :=
    { (starRingEnd ℂ) with
      commutes' := fun r => conj_fixed ht r.property }
  exact (isAlgebraic_algHom_iff f f.injective).mpr hz

/-- An exceptional weight is real or purely imaginary. -/
theorem on_axis (h : OneLine t) (ht : conj t = t) (ha : IsAlgebraic ℚ a)
    (he : IsAlgebraic (base t) (exp (a * t))) :
    conj a = a ∨ conj a = -a := by
  by_cases h0 : a = 0
  · simp [h0]
  let f := (Complex.conjAe.restrictScalars ℚ).toAlgHom
  have hac : IsAlgebraic ℚ (conj a) := (isAlgebraic_algHom_iff f f.injective).mpr ha
  have hc := conj_alg ht he
  rw [← Complex.exp_conj, map_mul, ht] at hc
  obtain ⟨q, hq⟩ := h a (conj a) ha hac h0 he hc
  have hq' := congrArg (starRingEnd ℂ) hq
  rw [show conj (conj a) = a by simp, map_mul, map_ratCast, hq, ← mul_assoc, ← sq] at hq'
  have hs : (q : ℂ) ^ 2 = 1 := by
    apply mul_right_cancel₀ h0
    rw [one_mul, ← hq']
  rcases sq_eq_one_iff.mp hs with heq | heq
  · left; rw [hq, heq, one_mul]
  · right; rw [hq, heq, neg_one_mul]

/-- This works for every value of the logarithm, with no chosen branch. -/
theorem slope_transcendental (h : OneLine t) (ht : conj t = t) (ht0 : t ≠ 0)
    (hθ : IsAlgebraic ℚ θ) (hu : exp u = γ) (hg : IsAlgebraic (base t) γ)
    (hnr : conj γ ≠ γ) (hnu : γ * conj γ ≠ 1) :
    Transcendental ℚ ((θ * t + u) / t) := by
  intro hs
  let b := (θ * t + u) / t - θ
  have hb : IsAlgebraic ℚ b := hs.sub hθ
  have he : exp (b * t) = γ := by
    rw [show b * t = u by unfold b; rw [sub_mul, div_mul_cancel₀ _ ht0, add_sub_cancel_left]]
    exact hu
  have hav : IsAlgebraic (base t) (exp (b * t)) := he.symm ▸ hg
  have hc : conj γ = exp (conj b * t) := by
    rw [← he, ← Complex.exp_conj, map_mul, ht]
  rcases on_axis h ht hb hav with heq | heq
  · exact hnr (by rw [hc, heq, he])
  · apply hnu
    rw [hc, heq, neg_mul, Complex.exp_neg, ← he, mul_inv_cancel₀ (Complex.exp_ne_zero _)]

end FormalDerivativeSchanuel.ExceptionalWeight
