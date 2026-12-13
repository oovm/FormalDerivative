module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Basic.Real.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

public section

/-! The distribution of fixed-point counts in a finite transitive action has mass and first moment one. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open MulAction
open scoped Classical

variable (G X : Type*) [Group G] [MulAction G X] [Fintype G] [Fintype X]

noncomputable def fixedPointShare (k : ℕ) : ℝ :=
  (∑ g : G, if Fintype.card (fixedBy X g) = k then (1:ℝ) else 0) / Fintype.card G

theorem fixedPointShare_nonneg (k : ℕ) : 0 ≤ fixedPointShare G X k := by
  unfold fixedPointShare
  exact div_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) (Nat.cast_nonneg _)

theorem fixedPointShare_pos (g : G) :
    0 < fixedPointShare G X (Nat.card (fixedBy X g)) := by
  unfold fixedPointShare
  refine div_pos (sum_pos' (fun _ _ => by split <;> norm_num) ?_)
    (by exact_mod_cast Fintype.card_pos)
  exact ⟨g, mem_univ _, by simp [Nat.card_eq_fintype_card]⟩

theorem fixedPointShare_sum (f : ℕ → ℝ) :
    (∑ k ∈ range (Fintype.card X + 1), f k * fixedPointShare G X k) =
      (∑ g : G, f (Fintype.card (fixedBy X g))) / Fintype.card G := by
  unfold fixedPointShare
  simp_rw [← mul_div_assoc, mul_sum]
  rw [← Finset.sum_div, sum_comm]
  congr 1
  refine sum_congr rfl fun g _ => ?_
  have hm : Fintype.card (fixedBy X g) ∈ range (Fintype.card X + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le (Fintype.card_le_of_injective _
      (Subtype.val_injective : Function.Injective (Subtype.val : fixedBy X g → X))))
  rw [sum_eq_single_of_mem _ hm]
  · simp
  · intro k _ hk
    rw [ite_eq_right (Ne.symm hk),mul_zero]

theorem fixedPointShare_mass :
    ∑ k ∈ range (Fintype.card X + 1), fixedPointShare G X k = 1 := by
  have hp : (Fintype.card G:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simpa [hp] using fixedPointShare_sum G X (fun _ => 1)

theorem fixedPointShare_mean [Nonempty X] [IsPretransitive G X] :
    (∑ k ∈ range (Fintype.card X + 1), (k:ℝ) * fixedPointShare G X k) = 1 := by
  let _ : Unique (orbitRel.Quotient G X) := Classical.choice
    ((pretransitive_iff_unique_quotient_of_nonempty G X).mp inferInstance)
  have he := sum_card_fixedBy_eq_card_orbits_mul_card_group G X
  rw [Fintype.card_unique,one_mul] at he
  have hp : (Fintype.card G:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [fixedPointShare_sum G X (fun k => (k:ℝ)),← Nat.cast_sum,he,div_self hp]

end FormalDerivativeElementary
