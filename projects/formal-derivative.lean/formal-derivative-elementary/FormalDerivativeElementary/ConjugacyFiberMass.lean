module

public import FormalDerivativeElementary.ConjugacyMass
import Mathlib.Tactic

public section

/-! A conjugation-invariant probability supported on one class assigns reciprocal class size to each representative. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped Classical

variable {G : Type*} [Group G] [Fintype G]

theorem conjugacyMass_card_mul (g : G) :
    (Fintype.card G : ℝ) * conjugacyMass (ConjClasses.mk g) =
      ∑ t : G, if ConjClasses.mk t = ConjClasses.mk g then (1:ℝ) else 0 := by
  have h := conjugacyMass_sum (G := G)
    (fun C => if C = ConjClasses.mk g then 1 else 0)
  simp only [ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true] at h
  rw [h,mul_div_cancel₀ _ (by exact_mod_cast Fintype.card_pos.ne')]

theorem conjugacyFiber_normalize (m : G → ℝ) (hs : ∑ t, m t = 1)
    (hc : ∀ g t : G, IsConj g t → m g = m t)
    (g : G) (hz : ∀ t : G, ¬ IsConj t g → m t = 0) :
    (Fintype.card G : ℝ) * conjugacyMass (ConjClasses.mk g) * m g = 1 := by
  rw [conjugacyMass_card_mul,Finset.sum_mul]
  conv_rhs => rw [← hs]
  refine sum_congr rfl fun t _ => ?_
  split
  · rename_i h
    rw [one_mul,hc t g (ConjClasses.mk_eq_mk_iff_isConj.mp h)]
  · rename_i h
    rw [zero_mul,hz t (mt ConjClasses.mk_eq_mk_iff_isConj.mpr h)]

end FormalDerivativeElementary
