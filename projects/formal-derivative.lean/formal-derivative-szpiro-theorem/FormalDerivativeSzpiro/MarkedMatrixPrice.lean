import FormalDerivativeSzpiro.MarkedOutput

/-! On a marked point the gain in the alternative column forces a
price on the very row producing a common nonzero output. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero

variable {K : Type*} [Field K]

variable [NumberField K]

theorem marked_matrix_price {ι L R C : Type*} [Fintype ι] [Nonempty ι]
    {δ B : ℝ} {S : Set K} {z : K} {x y : 𝓞 K} {T : ℕ}
    (hz : badPoint δ B S z) (hxy : boxedPair z x y) (hT : 0 < T)
    (G : Matrix R ι K) (P : L → Matrix ι C K) (r : R) (c : C)
    {w : K} (hw : w ≠ 0) (he : ∀ l, (G * P l) r c = w)
    {g : AbsoluteValue K ℝ → ℝ} (hg : finiteTerms g)
    (hp : ∀ v : AbsoluteValue K ℝ, ∃ l, ∀ i,
      v (P l i c) ≤ min (v ((x : K)^T)) (v ((y : K)^T)))
    (hG : ∀ v, ∀ i, v (G r i) ≤ Real.exp (g v)) :
    T * (joint z + B) + δ * (T * markedHeight z) <
      placeSum g + (totalWeight K : ℝ) * Real.log (Fintype.card ι) := by
  obtain ⟨hf, hs⟩ := boxed_saving hz hxy hT
  have hm := matrix_output_cost G P r c hw he hf hg (by
    intro v
    obtain ⟨l, hl⟩ := hp v
    refine ⟨l, fun i => (hl i).trans ?_⟩
    unfold lowerLog
    rcases le_total (Real.log (v ((x : K)^T))) (Real.log (v ((y : K)^T))) with h|h
    · rw [min_eq_left h, Real.exp_log (v.pos (pow_ne_zero T hxy.1))]
      exact min_le_left _ _
    · rw [min_eq_right h, Real.exp_log (v.pos (pow_ne_zero T hxy.2.1))]
      exact min_le_right _ _) hG
  linarith only [hs, hm]

/-- The disjoint two-row columns (x^T,0) and (0,y^T) force the
projective class of any common nonzero decoder, with no cardinality loss. -/
theorem pair_output_height {x y a b : K} {T : ℕ} (hx : x ≠ 0)
    (he : a*x^T = b*y^T) (hw : a*x^T ≠ 0) :
    logHeight ![a,b] = T * logHeight₁ (y/x) := by
  have hb : b ≠ 0 := left_ne_zero_of_mul (he ▸ hw : b*y^T ≠ 0)
  have hr : a / b = (y/x)^T := by
    rw [div_pow, div_eq_div_iff hb (pow_ne_zero T hx), mul_comm (y^T)]
    exact he
  rw [← logHeight₁_div_eq_logHeight, hr, logHeight₁_pow]

theorem marked_pair_price {δ B : ℝ} {S : Set K} {z a b : K}
    {x y : 𝓞 K} {T : ℕ} (hz : badPoint δ B S z) (hxy : boxedPair z x y) (hT : 0 < T)
    (he : a*(x : K)^T = b*(y : K)^T) (hw : a*(x : K)^T ≠ 0) :
    T * (joint z + B) + δ * (T * markedHeight z) < logHeight ![a,b] := by
  have hs := (boxed_saving hz hxy hT).2
  rw [(lower_power hxy.1 hxy.2.1 T).2] at hs
  rw [pair_output_height hxy.1 he hw]
  linarith only [hs]

end FormalDerivative.Szpiro.FieldProfile.Line
