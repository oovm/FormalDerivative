module

public import Mathlib.NumberTheory.Height.NumberField
import Mathlib.Tactic

public section

/-! A nontrivial involution gives inverse pairs of arbitrarily large
height in the original field, via a single translated quotient. -/

namespace FormalDerivativeElementary
open NumberField Height
set_option autoImplicit false

variable {K : Type*} [Field K] [NumberField K]

theorem unbounded_inverse_pairs (e : K ≃+* K) (he : Function.Involutive e)
    {a : K} (ha : a ≠ e a) (B : ℝ) :
    ∃ x : K, x ≠ 0 ∧ e x = x⁻¹ ∧ B < logHeight₁ x := by
  have h0 (n : ℕ) : a + n ≠ 0 := by
    intro h
    have hg := congrArg e h
    rw [map_add,map_natCast,map_zero] at hg
    exact ha (add_right_cancel (h.trans hg.symm))
  have h1 (n : ℕ) : e a + n ≠ 0 := by
    simpa only [map_add,map_natCast] using (map_ne_zero_iff e e.injective).mpr (h0 n)
  let f := fun n : ℕ => (a+n)/(e a+n)
  have hf : Function.Injective f := by
    intro m n h
    have hm := (div_eq_div_iff (h1 m) (h1 n)).mp h
    have hmul : (a-e a)*((n:K)-m) = 0 := by linear_combination hm
    exact_mod_cast (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr ha))).symm
  have hi := Set.infinite_range_of_injective hf
  by_contra! hb
  refine hi ((NumberField.finite_setOfPred_logHeight₁_le K B).subset ?_)
  rintro _ ⟨n,rfl⟩
  exact hb _ (div_ne_zero (h0 n) (h1 n)) (by simp [f,he a])

end FormalDerivativeElementary
