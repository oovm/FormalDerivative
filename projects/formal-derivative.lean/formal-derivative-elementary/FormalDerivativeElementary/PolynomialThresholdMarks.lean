module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

public section

/-! Mark the threshold crossings once for the whole family; one strict winner survives on each unmarked closed interval. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Polynomial
open scoped Classical

variable {ι : Type*} [Fintype ι]

@[expose] noncomputable def thresholdMarks (P : ι → ℝ[X]) (q : ℝ) : Finset ℝ :=
  Finset.univ.biUnion fun i => (P i - C q).roots.toFinset

theorem thresholdMarks_card (P : ι → ℝ[X]) (q : ℝ) {n : ℕ}
    (hd : ∀ i, (P i).natDegree ≤ n) :
    (thresholdMarks P q).card ≤ Fintype.card ι * n := by
  unfold thresholdMarks
  refine Finset.card_biUnion_le.trans ?_
  refine (Finset.sum_le_sum (g := fun _ : ι => n) (fun i _ => ?_)).trans (by simp)
  exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
    ((natDegree_sub_le _ _).trans (max_le (hd i) (by simp))))

theorem thresholdMarks_persist {P : ι → ℝ[X]} {q l r : ℝ}
    (hclear : ∀ x ∈ Set.Icc l r, x ∉ thresholdMarks P q) {i : ι}
    (hi : q < (P i).eval l) : ∀ x ∈ Set.Icc l r, q < (P i).eval x := by
  intro x hx
  by_contra! h
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc' hx.1 (P i).continuous.continuousOn
    (show q ∈ Set.Icc ((P i).eval x) ((P i).eval l) from ⟨h,hi.le⟩)
  have hn : P i - C q ≠ 0 := sub_ne_zero.mpr fun ha => by simp [ha] at hi
  apply hclear y ⟨hy.1,hy.2.trans hx.2⟩
  unfold thresholdMarks
  refine mem_biUnion.mpr ⟨i,mem_univ _,Multiset.mem_toFinset.mpr ((mem_roots hn).mpr ?_)⟩
  rw [IsRoot,eval_sub,eval_C]
  exact sub_eq_zero.mpr he

end FormalDerivativeElementary
