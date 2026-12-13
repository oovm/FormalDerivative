import FormalDerivativeSzpiro.MarkedInverseCredits

/-! Even on the original fourth-power test, crediting just the larger
of the two compensations does not yield a slope below one. This is a
counterexample to a proposed estimate, not to the support conjecture. -/

namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height Filter
open scoped Classical WithZero
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K : Type*} [Field K] [NumberField K] [IsCMField K]

theorem inverse_single_credit_gap {t : K} (ht : t ≠ 0)
    (hi : IsCMField.complexConj K t = t⁻¹) (hh : 0 < logHeight₁ t) :
    let u := IsCMField.complexConj K t
    logHeight₁ t - traceSupport t - archError K ≤
      movingRepeat t u - max (joint (-t) - movingSupport t u) (extraContact t u) := by
  obtain ⟨hn,hs,hm⟩ := cm_inverse_mass ht hi hh
  have hc := inverse_credit_bound ht hs hn hi
  dsimp only at hc ⊢
  linarith only [hm,hc]

theorem cm_fourth_single_credit_fails (K : Type*) [Field K] [NumberField K] [IsCMField K] :
    ∃ x : K, 0 < logHeight₁ x ∧ ∀ a C : ℝ, a < 1 →
      ∀ᶠ n : ℕ in atTop, let z := (x^n)^4; let u := IsCMField.complexConj K (-z);
        z ≠ 0 ∧ z ≠ 1 ∧ -z ≠ u ∧
        a * logHeight₁ z + C + max (joint z - movingSupport (-z) u) (extraContact (-z) u) <
          movingRepeat (-z) u := by
  obtain ⟨x,hx,hi,hh⟩ := cm_inverse_base K
  refine ⟨x,hh,fun a C ha => ?_⟩
  have hp : 0 < (1-a)*4*logHeight₁ x := by have := sub_pos.mpr ha; positivity
  have hlim : Tendsto (fun n : ℕ => (1-a)*4*logHeight₁ x * n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hp
  filter_upwards [hlim.eventually (eventually_gt_atTop (C + traceSupport x + archError K)),
    eventually_gt_atTop (0:ℕ)] with n hlarge hn
  let z := (x^n)^4
  have hz : z ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hx)
  have hh' : logHeight₁ z = 4*((n:ℝ)*logHeight₁ x) := by
    rw [show z = (x^n)^4 from rfl,logHeight₁_pow,logHeight₁_pow]
    norm_num
  have hpos : 0 < logHeight₁ (-z) := by rw [logHeight₁_neg,hh']; positivity
  have he : IsCMField.complexConj K (-z) = (-z)⁻¹ := by
    simp only [z,map_neg,map_pow,hi,inv_pow,inv_neg]
  have hs : traceSupport (-z) = traceSupport x := by
    have neg (y : K) : chartRad (-y) = chartRad y := by
      exact finsum_congr fun P => by simp only [firstLayer,Valuation.map_neg]
    rw [traceSupport,inv_neg,neg,neg,show z = (x^n)^4 from rfl,← inv_pow,← inv_pow,
      chartRad_pos_power _ (by decide : 0 < 4),chartRad_pos_power _ (by decide : 0 < 4),
      chartRad_pos_power _ hn,chartRad_pos_power _ hn,traceSupport]
  obtain ⟨hne,h1,_⟩ := cm_inverse_mass (neg_ne_zero.mpr hz) he hpos
  have hg := inverse_single_credit_gap (neg_ne_zero.mpr hz) he hpos
  dsimp only at hg
  rw [neg_neg,logHeight₁_neg,hs] at hg
  refine ⟨hz,fun h => h1 (by rw [show z = 1 from h,neg_add_cancel]),hne,?_⟩
  change a * logHeight₁ z + C + _ < _
  rw [hh'] at hg ⊢
  linarith only [hg,hlarge]

end FormalDerivative.Szpiro.FieldProfile.Line
