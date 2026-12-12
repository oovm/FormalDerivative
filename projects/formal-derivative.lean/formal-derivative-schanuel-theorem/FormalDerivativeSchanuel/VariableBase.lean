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

/-- If the difference with the conjugate is a prescribed irrational
multiple of t, the two original exponentials cannot both be algebraic over t. -/
theorem LinesOver.difference_rank (h : LinesOver t) (ht : conj t = t)
    (htx : Transcendental ℚ t) (hc : IsAlgebraic ℚ c) (hirr : ∀ q : ℚ, c ≠ (q : ℂ))
    (hid : y - conj y = c * t) :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ
      ↥(IntermediateField.adjoin ℚ ({t, y, exp t, exp y} : Set ℂ)) := by
  have ht0 : t ≠ 0 := fun he => htx (he.symm ▸ isAlgebraic_zero)
  by_cases he : IsAlgebraic (base t) (exp t)
  · have hy := h.conjugate_obstruction ht (alg_parameter t) ht0 hc hirr he hid
    exact rank_from_value htx (IntermediateField.subset_adjoin ℚ _ (by simp))
      hy (IntermediateField.subset_adjoin ℚ _ (by simp))
  · exact rank_from_value htx (IntermediateField.subset_adjoin ℚ _ (by simp))
      (show Transcendental (base t) (exp t) from he)
      (IntermediateField.subset_adjoin ℚ _ (by simp))

/-- The real component is unrestricted. In particular it may be t². -/
theorem LinesOver.real_plus_I_rank (h : LinesOver t) (ht : conj t = t)
    (htx : Transcendental ℚ t) (hr : conj z = z) :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ
      ↥(IntermediateField.adjoin ℚ ({t, z + I * t, exp t, exp (z + I * t)} : Set ℂ)) := by
  apply h.difference_rank ht htx (alg_I.add alg_I) twice_I_irr
  rw [map_add, map_mul, conj_I, ht, hr]
  ring

/-- Recover the moving base z+t by multiplying exp(y) by exp(t).
Its conjugate is used only inside the proof. -/
theorem LinesOver.moving_rank (h : LinesOver t) (ht : conj t = t)
    (htx : Transcendental ℚ t) (hr : conj z = z) (hn : z + t ≠ 0) :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ
      ↥(IntermediateField.adjoin ℚ
        ({t, z + I * (z + t), exp t, exp (z + I * (z + t))} : Set ℂ)) := by
  let y := z + I * (z + t)
  let L := IntermediateField.adjoin ℚ ({t, y, exp t, exp y} : Set ℂ)
  have htL : t ∈ L := IntermediateField.subset_adjoin ℚ _ (by simp)
  have hyL : y ∈ L := IntermediateField.subset_adjoin ℚ _ (by simp)
  by_cases hy : IsAlgebraic (base t) y
  · by_cases he : IsAlgebraic (base t) (exp t)
    · have hsum : IsAlgebraic (base t) (z + t) := by
        have hdiv := (hy.add (alg_parameter t)).mul
          ((isAlgebraic_one.add alg_I).extendScalars (algebraMap ℚ (base t)).injective).inv
        have hid : y + t = (z + t) * (1 + I) := by unfold y; ring
        have hi : (1 : ℂ) + I ≠ 0 := by
          intro ha
          have hh := congrArg Complex.re ha
          norm_num at hh
        rwa [hid, mul_assoc, mul_inv_cancel₀ hi, mul_one] at hdiv
      have hd := h.diagonal_exp ht hsum hn (by rw [map_add, hr, ht])
      have hyexp : Transcendental (base t) (exp y) := by
        intro ha
        apply hd
        rw [show (1 + I) * (z + t) = y + t by unfold y; ring, exp_add]
        exact ha.mul he
      exact rank_from_value htx htL hyexp (IntermediateField.subset_adjoin ℚ _ (by simp [y]))
    · exact rank_from_value htx htL (show Transcendental (base t) (exp t) from he)
        (IntermediateField.subset_adjoin ℚ _ (by simp))
  · exact rank_from_value htx htL (show Transcendental (base t) y from hy) hyL

/-- The two quadratic examples use different base directions. -/
theorem LinesOver.quadratic_examples (h : LinesOver t) (ht : conj t = t)
    (htx : Transcendental ℚ t) :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ
      ↥(IntermediateField.adjoin ℚ
        ({t, t ^ 2 + I * t, exp t, exp (t ^ 2 + I * t)} : Set ℂ)) ∧
    (2 : Cardinal) ≤ Algebra.trdeg ℚ
      ↥(IntermediateField.adjoin ℚ
        ({t, t ^ 2 + I * (t ^ 2 + t), exp t, exp (t ^ 2 + I * (t ^ 2 + t))} : Set ℂ)) := by
  have hr : conj (t ^ 2) = t ^ 2 := by rw [map_pow, ht]
  refine ⟨h.real_plus_I_rank ht htx hr, h.moving_rank ht htx hr ?_⟩
  intro hz
  have hm : t * (t + 1) = 0 := by linear_combination hz
  rcases mul_eq_zero.mp hm with he | he
  · exact htx (he.symm ▸ isAlgebraic_zero)
  · have ht1 : t = -1 := eq_neg_of_add_eq_zero_left he
    exact htx (ht1.symm ▸ isAlgebraic_one.neg)

end FormalDerivativeSchanuel.ExceptionalWeight
