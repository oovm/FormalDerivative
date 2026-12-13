module

public import FormalDerivativeElementary.FixedPointDistribution
public import Mathlib.Algebra.Group.ConjFinite
public import Mathlib.GroupTheory.GroupAction.FixedPoints
import Mathlib.Tactic

public section

/-! The uniform average on a finite group splits into its actual class masses, with fixed counts constant on each class. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped Classical
open MulAction

variable {G : Type*} [Group G] (X : Type*) [MulAction G X]

theorem fixedCount_conjugate {g h : G} (he : IsConj g h) :
    Nat.card (fixedBy X g) = Nat.card (fixedBy X h) := by
  obtain ⟨t,rfl⟩ := isConj_iff.mp he
  apply Nat.card_congr
  refine (MulAction.toPerm t).subtypeEquiv ?_
  intro x
  change x ∈ fixedBy X g ↔ t • x ∈ fixedBy X (t * g * t⁻¹)
  simp only [mem_fixedBy,mul_smul,inv_smul_smul]
  exact (MulAction.toPerm t).injective.eq_iff.symm

noncomputable def classFixedCount (C : ConjClasses G) : ℕ :=
  Nat.card (fixedBy X (ConjClasses.mk_surjective C).choose)

theorem classFixedCount_mk (g : G) :
    classFixedCount X (ConjClasses.mk g) = Nat.card (fixedBy X g) :=
  fixedCount_conjugate X (ConjClasses.mk_eq_mk_iff_isConj.mp
    (ConjClasses.mk_surjective (ConjClasses.mk g)).choose_spec)

variable [Fintype G]

noncomputable def conjugacyMass (C : ConjClasses G) : ℝ :=
  (∑ g : G, if ConjClasses.mk g = C then (1:ℝ) else 0) / Fintype.card G

theorem conjugacyMass_pos (C : ConjClasses G) : 0 < conjugacyMass C := by
  obtain ⟨g,rfl⟩ := ConjClasses.mk_surjective C
  unfold conjugacyMass
  refine div_pos (sum_pos' (fun _ _ => by split <;> norm_num) ?_)
    (by exact_mod_cast Fintype.card_pos)
  exact ⟨g,mem_univ _,by simp⟩

theorem conjugacyMass_sum (f : ConjClasses G → ℝ) :
    (∑ C, f C * conjugacyMass C) = (∑ g : G, f (ConjClasses.mk g)) / Fintype.card G := by
  unfold conjugacyMass
  simp_rw [← mul_div_assoc,mul_sum]
  rw [← Finset.sum_div,sum_comm]
  simp

end FormalDerivativeElementary
