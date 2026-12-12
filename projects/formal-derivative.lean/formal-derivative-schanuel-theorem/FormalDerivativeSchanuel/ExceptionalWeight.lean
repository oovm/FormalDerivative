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

/-- A known nonzero factor in the algebraic closure can be cancelled. -/
theorem displaced_exp (h : OneLine t) (hθ : IsAlgebraic ℚ θ)
    (hirr : ∀ q : ℚ, θ ≠ (q : ℂ)) (hu : exp u = γ)
    (hg : IsAlgebraic (base t) γ) :
    Transcendental (base t) (exp t) ∨ Transcendental (base t) (exp (θ * t + u)) := by
  by_cases ht : IsAlgebraic (base t) (exp t)
  · right
    intro hy
    have he : IsAlgebraic (base t) (exp (θ * t)) := by
      have hm := hy.mul hg.inv
      rw [exp_add, hu, mul_assoc, mul_inv_cancel₀ (hu ▸ exp_ne_zero u), mul_one] at hm
      exact hm
    obtain ⟨q, hq⟩ := h 1 θ isAlgebraic_one hθ one_ne_zero (by simpa using ht) he
    exact hirr q (by simpa using hq)
  · exact Or.inl ht

private theorem rank_from_value {L : IntermediateField ℚ ℂ} {b : ℂ}
    (ht : Transcendental ℚ t) (htL : t ∈ L) (hb : Transcendental (base t) b) (hbL : b ∈ L) :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ L := by
  let w : Option Unit → L := fun i => i.elim ⟨b, hbL⟩ (fun _ => ⟨t, htL⟩)
  have hi : AlgebraicIndependent ℚ w := by
    apply AlgebraicIndependent.of_comp L.val
    have he : L.val ∘ w = fun i : Option Unit => i.elim b (fun _ => t) := by
      funext i
      cases i <;> rfl
    rw [he]
    apply AlgebraicIndependent.option_iff.mpr
    exact ⟨(algebraicIndependent_singleton_iff ()).mpr ht, by rwa [Set.range_const]⟩
  simpa only [Cardinal.mk_option, Cardinal.mk_eq_one Unit, one_add_one_eq_two]
    using hi.cardinalMk_le_trdeg

/-- The rank bound is for the actual four graph coordinates, with no need to
adjoin the logarithmic factor or its value to the target field. -/
theorem graph_rank (h : OneLine t) (ht : Transcendental ℚ t)
    (hθ : IsAlgebraic ℚ θ) (hirr : ∀ q : ℚ, θ ≠ (q : ℂ))
    (hu : exp u = γ) (hg : IsAlgebraic (base t) γ) :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ
      ↥(IntermediateField.adjoin ℚ ({t, θ * t + u, exp t, exp (θ * t + u)} : Set ℂ)) := by
  rcases displaced_exp h hθ hirr hu hg with he | he
  · exact rank_from_value ht (IntermediateField.subset_adjoin ℚ _ (by simp))
      he (IntermediateField.subset_adjoin ℚ _ (by simp))
  · exact rank_from_value ht (IntermediateField.subset_adjoin ℚ _ (by simp))
      he (IntermediateField.subset_adjoin ℚ _ (by simp))

/-- Every branch above t + i has transcendental slope and gives the rank bound. -/
theorem shift_I (h : OneLine t) (ht : Transcendental ℚ t) (hr : conj t = t)
    (hθ : IsAlgebraic ℚ θ) (hirr : ∀ q : ℚ, θ ≠ (q : ℂ)) (hu : exp u = t + I) :
    Transcendental ℚ ((θ * t + u) / t) ∧
    (2 : Cardinal) ≤ Algebra.trdeg ℚ
      ↥(IntermediateField.adjoin ℚ ({t, θ * t + u, exp t, exp (θ * t + u)} : Set ℂ)) := by
  have ht0 : t ≠ 0 := fun hz => ht (hz.symm ▸ isAlgebraic_zero)
  have htb : IsAlgebraic (base t) t :=
    isAlgebraic_algebraMap (⟨t, Algebra.subset_adjoin (Set.mem_singleton t)⟩ : base t)
  have hi : IsAlgebraic (base t) I := by
    apply IsAlgebraic.of_pow (show 0 < 2 by decide)
    rw [I_sq]
    exact isAlgebraic_one.neg
  have hg := htb.add hi
  refine ⟨slope_transcendental h hr ht0 hθ hu hg ?_ ?_, graph_rank h ht hθ hirr hu hg⟩
  · rw [map_add, hr, conj_I]
    intro he
    have him := congrArg Complex.im (add_left_cancel he)
    norm_num at him
  · rw [map_add, hr, conj_I, ← sub_eq_add_neg, ← sq_sub_sq, I_sq]
    intro he
    have hz : t ^ 2 = 0 := by linear_combination he
    exact pow_ne_zero 2 ht0 hz

end FormalDerivativeSchanuel.ExceptionalWeight
