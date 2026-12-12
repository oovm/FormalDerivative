import FormalDerivativeSchanuel.ExceptionalWeight

/-!
# Conjugate directions based at an element algebraic over the parameter

The approximation argument that supplies the line bound is separate.
The base point may now be a nonconstant algebraic function of t.
-/

noncomputable section

namespace FormalDerivativeSchanuel.ExceptionalWeight

open Complex
open scoped ComplexConjugate

/-- In the algebraic closure of ℚ(t), graph directions on each algebraic
line are rationally proportional. The two directions need not contain t. -/
def LinesOver (t : ℂ) : Prop :=
  ∀ z c : ℂ, IsAlgebraic (base t) z → z ≠ 0 → IsAlgebraic ℚ c →
    IsAlgebraic (base t) (exp z) → IsAlgebraic (base t) (exp (c * z)) →
    ∃ q : ℚ, c = q

variable {t z c y : ℂ}

private theorem alg_parameter (t : ℂ) : IsAlgebraic (base t) t :=
  isAlgebraic_algebraMap (⟨t, Algebra.subset_adjoin (Set.mem_singleton t)⟩ : base t)

/-- The earlier fixed argument restriction is a consequence. -/
theorem LinesOver.oneLine (h : LinesOver t) (ht : t ≠ 0) : OneLine t := by
  intro a b ha hb ha0 he hf
  have hat : IsAlgebraic (base t) a :=
    ha.extendScalars (algebraMap ℚ (base t)).injective
  have hid : b * a⁻¹ * (a * t) = b * t := by field_simp
  obtain ⟨q, hq⟩ := h (a * t) (b * a⁻¹) (hat.mul (alg_parameter t))
    (mul_ne_zero ha0 ht) (hb.mul ha.inv) he (by rwa [hid])
  exact ⟨q, by rw [← hq, mul_assoc, inv_mul_cancel₀ ha0, mul_one]⟩

/-- The exponential quotient between a point and its conjugate is
incompatible with a second rationally independent weight on the same line. -/
theorem LinesOver.conjugate_obstruction (h : LinesOver t) (ht : conj t = t)
    (hz : IsAlgebraic (base t) z) (hz0 : z ≠ 0)
    (hc : IsAlgebraic ℚ c) (hirr : ∀ q : ℚ, c ≠ (q : ℂ))
    (he : IsAlgebraic (base t) (exp z)) (hid : y - conj y = c * z) :
    Transcendental (base t) (exp y) := by
  intro hy
  have hcj := conj_alg ht hy
  rw [← Complex.exp_conj] at hcj
  have hf : IsAlgebraic (base t) (exp (c * z)) := by
    rw [← hid, exp_sub, div_eq_mul_inv]
    exact hy.mul hcj.inv
  obtain ⟨q, hq⟩ := h z c hz hz0 hc he hf
  exact hirr q hq

private theorem alg_I : IsAlgebraic ℚ I := by
  apply IsAlgebraic.of_pow (show 0 < 2 by decide)
  rw [I_sq]
  exact isAlgebraic_one.neg

private theorem twice_I_irr (q : ℚ) : I + I ≠ (q : ℂ) := by
  intro he
  have h := congrArg Complex.im he
  norm_num at h

/-- With a nonzero real base z algebraic over t, exp((1+i)z) cannot
be algebraic over t. No assumption is made about exp(z). -/
theorem LinesOver.diagonal_exp (h : LinesOver t) (ht : conj t = t)
    (hz : IsAlgebraic (base t) z) (hz0 : z ≠ 0) (hr : conj z = z) :
    Transcendental (base t) (exp ((1 + I) * z)) := by
  intro hy
  have hc := conj_alg ht hy
  rw [← exp_conj, map_mul, map_add, map_one, conj_I, hr] at hc
  have he : IsAlgebraic (base t) (exp z) := by
    apply IsAlgebraic.of_pow (show 0 < 2 by decide)
    have hmul := hy.mul hc
    rw [← exp_add, show (1 + I) * z + (1 + -I) * z = z + z by ring, exp_add] at hmul
    rwa [sq]
  exact h.conjugate_obstruction ht hz hz0 (alg_I.add alg_I) twice_I_irr he
    (y := (1 + I) * z) (by rw [map_mul, map_add, map_one, conj_I, hr]; ring) hy

end FormalDerivativeSchanuel.ExceptionalWeight
