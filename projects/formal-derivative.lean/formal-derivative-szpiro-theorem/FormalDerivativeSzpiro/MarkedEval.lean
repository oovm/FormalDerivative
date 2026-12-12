import FormalDerivativeSzpiro.MarkedEscape
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Order.Filter.Germ.Basic

/-! The same sequence of high points realizes the rational function
field in germs at infinity. No common cutoff for all denominators is required. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero

variable {K : Type*} [Field K]
variable [NumberField K] {t : ℕ → K}
open Filter
open scoped RatFunc Polynomial

theorem escape_rational_poly
    (hh : Tendsto (fun n => logHeight (jac (t n))) atTop atTop)
    {p : ℚ[X]} (hp : p ≠ 0) :
    ∀ᶠ n in atTop, p.eval₂ (algebraMap ℚ K) (t n) ≠ 0 := by
  have hm : p.map (algebraMap ℚ K) ≠ 0 := Polynomial.map_ne_zero hp
  simpa only [Polynomial.eval_map] using escape_polynomial hh hm

noncomputable def specialize (a : K) (f : ℚ⟮X⟯) : K :=
  f.num.eval₂ (algebraMap ℚ K) a / f.denom.eval₂ (algebraMap ℚ K) a

theorem eval_ne
    (hh : Tendsto (fun n => logHeight (jac (t n))) atTop atTop)
    {f : ℚ⟮X⟯} (hf : f ≠ 0) :
    ∀ᶠ n in atTop, specialize (t n) f ≠ 0 := by
  filter_upwards [escape_rational_poly hh (RatFunc.num_ne_zero hf),
    escape_rational_poly hh f.denom_ne_zero] with n hn hd
  exact div_ne_zero hn hd

noncomputable def evalGerm
    (hh : Tendsto (fun n => logHeight (jac (t n))) atTop atTop) :
    ℚ⟮X⟯ →+* Germ (atTop : Filter ℕ) K where
  toFun f := ↑(fun n => specialize (t n) f)
  map_zero' := by
    rw [← Germ.coe_zero]
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun n => by simp [specialize]
  map_one' := by
    rw [← Germ.coe_one]
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun n => by simp [specialize]
  map_add' f g := by
    rw [← Germ.coe_add]
    apply Germ.coe_eq.mpr
    filter_upwards [escape_rational_poly hh f.denom_ne_zero,
      escape_rational_poly hh g.denom_ne_zero,escape_rational_poly hh (f+g).denom_ne_zero]
      with n hf hg hfg
    change specialize (t n) (f+g) = specialize (t n) f + specialize (t n) g
    unfold specialize
    rw [div_add_div _ _ hf hg,div_eq_div_iff hfg (mul_ne_zero hf hg)]
    simpa only [Polynomial.eval₂_mul,Polynomial.eval₂_add] using
      congrArg (Polynomial.eval₂ (algebraMap ℚ K) (t n)) (RatFunc.num_denom_add f g)
  map_mul' f g := by
    rw [← Germ.coe_mul]
    apply Germ.coe_eq.mpr
    filter_upwards [escape_rational_poly hh f.denom_ne_zero,
      escape_rational_poly hh g.denom_ne_zero,escape_rational_poly hh (f*g).denom_ne_zero]
      with n hf hg hfg
    change specialize (t n) (f*g) = specialize (t n) f * specialize (t n) g
    unfold specialize
    rw [div_mul_div_comm,div_eq_div_iff hfg (mul_ne_zero hf hg)]
    simpa only [Polynomial.eval₂_mul] using
      congrArg (Polynomial.eval₂ (algebraMap ℚ K) (t n)) (RatFunc.num_denom_mul f g)

theorem evalGerm_injective
    (hh : Tendsto (fun n => logHeight (jac (t n))) atTop atTop) :
    Function.Injective (evalGerm hh) :=
  (evalGerm hh).injective

theorem evalGerm_X
    (hh : Tendsto (fun n => logHeight (jac (t n))) atTop atTop) :
    evalGerm hh RatFunc.X = (t : Germ (atTop : Filter ℕ) K) :=
  Germ.coe_eq.mpr (Eventually.of_forall fun n => by
    change specialize (t n) RatFunc.X = t n
    simp [specialize])

end FormalDerivative.Szpiro.FieldProfile.Line
