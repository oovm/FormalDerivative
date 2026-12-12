import FormalDerivativeSzpiro.MarkedGrowth

/-! Specialization of the three charts is exact at every regular
parameter. All six expressions can be evaluated at the same point. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero

variable {K : Type*} [Field K]
variable [NumberField K]
open scoped RatFunc Polynomial
open Polynomial

theorem specialize_fraction {a : K} {f : ℚ⟮X⟯} (p q : ℚ[X])
    (h : f = algebraMap ℚ[X] ℚ⟮X⟯ p / algebraMap ℚ[X] ℚ⟮X⟯ q)
    (ha : q.eval₂ (algebraMap ℚ K) a ≠ 0) :
    specialize a f = p.eval₂ (algebraMap ℚ K) a / q.eval₂ (algebraMap ℚ K) a := by
  have hq : q ≠ 0 := by rintro rfl; simp at ha
  have hd := (RatFunc.denom_dvd (x := f) hq).mpr ⟨p,h⟩
  have hn : f.denom.eval₂ (algebraMap ℚ K) a ≠ 0 :=
    fun hz => ha (Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ hd hz)
  rw [specialize,div_eq_div_iff hn ha]
  simpa only [Polynomial.eval₂_mul] using
    congrArg (Polynomial.eval₂ (algebraMap ℚ K) a) ((RatFunc.num_mul_eq_mul_denom_iff hq).mpr h)

theorem specialize_chart {a : K} (ha : a ≠ 0) (hb : a+1 ≠ 0) (i : Fin 3) :
    specialize a (chart (RatFunc.X : ℚ⟮X⟯) i) = chart a i := by
  fin_cases i
  · change specialize a ((RatFunc.X : ℚ⟮X⟯)+1) = a+1
    rw [specialize_fraction (a := a) (X+1) 1 (by simp) (by simp)]
    simp
  · change specialize a (RatFunc.X : ℚ⟮X⟯)⁻¹ = a⁻¹
    rw [specialize_fraction (a := a) 1 X (by simp) (by simpa using ha)]
    simp
  · change specialize a (RatFunc.X / ((RatFunc.X : ℚ⟮X⟯)+1)) = a/(a+1)
    rw [specialize_fraction (a := a) X (X+1) (by simp) (by simpa using hb)]
    simp

theorem specialize_jac {a : K} (ha : a ≠ 0) (hb : a+1 ≠ 0) (i : Fin 3) :
    specialize a (jac (RatFunc.X : ℚ⟮X⟯) i) = jac a i := by
  fin_cases i
  · change specialize a (1/((RatFunc.X : ℚ⟮X⟯)+1)) = 1/(a+1)
    rw [specialize_fraction (a := a) 1 (X+1) (by simp) (by simpa using hb)]
    simp
  · change specialize a (-(1/(RatFunc.X : ℚ⟮X⟯))) = -(1/a)
    rw [specialize_fraction (a := a) (-1) X (by simp [neg_div]) (by simpa using ha)]
    simp [neg_div]
  · change specialize a (1/(RatFunc.X*((RatFunc.X : ℚ⟮X⟯)+1))) = 1/(a*(a+1))
    rw [specialize_fraction (a := a) 1 (X*(X+1)) (by simp) (by simpa using mul_ne_zero ha hb)]
    simp

theorem specialize_dlog {a : K} (ha : a ≠ 0) (hb : a+1 ≠ 0) (i : Fin 3) :
    let f := chart (RatFunc.X : ℚ⟮X⟯) i
    specialize a f = chart a i ∧ specialize a (ratFuncDerivative f / f) = jac a i ∧
      chart a i ≠ 0 ∧ jac a i ≠ 0 := by
  exact ⟨specialize_chart ha hb i,
    (congrArg (specialize a) (generic_dlog ℚ i).1).trans (specialize_jac ha hb i),
    regular ha hb i⟩

end FormalDerivative.Szpiro.FieldProfile.Line
