import FormalDerivativeSzpiro.MarkedSplitCubic

/-! Distinct fourth roots of the same value cannot be closer to
each other than their common radius at an infinite place. -/

namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height Filter
open scoped Classical WithZero
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K : Type*} [Field K] [NumberField K]

theorem fourth_separation (v : InfinitePlace K) {x y : K} (hne : x ≠ y)
    (he : v y = v x) (hd : v (x-y) < v x) : x^4 ≠ y^4 := by
  have h2 : v (2:K) = 2 := by simpa using v.map_natCast 2
  have hx : 0 < v x := (v.val.nonneg _).trans_lt hd
  intro h
  have hf : (x-y)*(x+y)*(x^2+y^2) = 0 := by
    rw [show (x-y)*(x+y)*(x^2+y^2) = x^4-y^4 by ring,h,sub_self]
  rcases mul_eq_zero.mp hf with h₁|h₁
  · have hn := (mul_eq_zero.mp h₁).resolve_left (sub_ne_zero.mpr hne)
    rw [show x-y = 2*x by linear_combination -hn,map_mul,h2] at hd
    linarith only [hd,hx]
  · have hv : v (x-y)^2 = 2 * v x * v x := by
      rw [← map_pow,show (x-y)^2 = -(2*x*y) by linear_combination h₁,
        show v (-(2*x*y)) = v (2*x*y) from map_neg_eq_map v.val _,map_mul,map_mul,h2,he]
    nlinarith only [hv,pow_lt_pow_left₀ hd (v.val.nonneg _) (by decide : 2 ≠ 0),sq_nonneg (v x)]

theorem splitCubic_regular [IsCMField K] {a : K} (ha : a ≠ 0)
    (hs : IsCMField.complexConj K a = -a) :
    ∀ᶠ n : ℕ in atTop, let x := splitCubic a n;
      x ≠ 0 ∧ x^4 ≠ 1 ∧ x^4 ≠ IsCMField.complexConj K (x^4) := by
  let v : InfinitePlace K := Classical.arbitrary _
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (v (4*a^3))),eventually_ge_atTop (2:ℕ)] with n hlarge hn
  let x := splitCubic a n
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hl : (n:ℝ) ≤ v x := (le_self_pow₀ (by linarith : (1:ℝ) ≤ n)
    (by decide : 3 ≠ 0)).trans (splitCubic_lower hs v n)
  have hd : x - IsCMField.complexConj K x = -(4*a^3) := splitCubic_difference hs n
  have hne : x ≠ IsCMField.complexConj K x :=
    sub_ne_zero.mp (by rw [hd]; exact neg_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero _ ha)))
  have h4 : x^4 ≠ IsCMField.complexConj K (x^4) := by
    rw [map_pow]
    refine fourth_separation v hne (IsCMField.infinitePlace_complexConj K v x) ?_
    rw [hd,show v (-(4*a^3)) = v (4*a^3) from map_neg_eq_map v.val _]
    exact lt_of_lt_of_le hlarge hl
  change x ≠ 0 ∧ x^4 ≠ 1 ∧ _
  exact ⟨fun h => hne (by rw [h,map_zero]),fun h => h4 (by rw [h,map_one]),h4⟩

end FormalDerivative.Szpiro.FieldProfile.Line
