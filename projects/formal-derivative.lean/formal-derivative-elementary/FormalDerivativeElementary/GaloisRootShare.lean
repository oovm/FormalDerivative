module

public import FormalDerivativeElementary.ConjugacyMass
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

public section

/-! Use the action on the complex roots to fix the two centering constants of an irreducible rational polynomial. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Polynomial

local instance complexSplitFact (P : ℚ[X]) : Fact ((P.map (algebraMap ℚ ℂ)).Splits) :=
  ⟨IsAlgClosed.splits _⟩

noncomputable def galoisRootShare (P : ℚ[X]) : ℕ → ℝ :=
  fixedPointShare P.Gal (P.rootSet ℂ)

theorem galoisRootShare_nonneg (P : ℚ[X]) (k : ℕ) : 0 ≤ galoisRootShare P k :=
  fixedPointShare_nonneg _ _ _

theorem galoisRootShare_pos {P : ℚ[X]} (g : P.Gal) :
    0 < galoisRootShare P (Nat.card (MulAction.fixedBy (P.rootSet ℂ) g)) :=
  fixedPointShare_pos P.Gal (P.rootSet ℂ) g

open scoped Classical

theorem galoisRootShare_classes {P : ℚ[X]} (hi : Irreducible P)
    {k : ℕ} (hk : k ≤ P.natDegree) :
    ∑ C : ConjClasses P.Gal with classFixedCount (P.rootSet ℂ) C = k,
      conjugacyMass C = galoisRootShare P k := by
  have hc := card_rootSet_eq_natDegree hi.separable (IsAlgClosed.splits (P.map (algebraMap ℚ ℂ)))
  have hm : k ∈ range (Fintype.card (P.rootSet ℂ) + 1) := by
    rw [hc]
    exact mem_range.mpr (Nat.lt_succ_of_le hk)
  have h := fixedPointShare_sum P.Gal (P.rootSet ℂ) (fun j => if j = k then 1 else 0)
  rw [sum_eq_single_of_mem k hm (fun j _ hj => by simp [hj])] at h
  have h' := conjugacyMass_sum (G := P.Gal)
    (fun C => if classFixedCount (P.rootSet ℂ) C = k then 1 else 0)
  simp only [classFixedCount_mk,← Nat.card_eq_fintype_card] at h h'
  rw [sum_filter]
  unfold galoisRootShare
  simpa [ite_mul] using h'.trans h.symm

theorem galoisRootShare_moments {P : ℚ[X]} (hi : Irreducible P) :
    (∑ k ∈ range (P.natDegree+1), galoisRootShare P k) = 1 ∧
    (∑ k ∈ range (P.natDegree+1), (k:ℝ) * galoisRootShare P k) = 1 := by
  have hc := card_rootSet_eq_natDegree hi.separable (IsAlgClosed.splits (P.map (algebraMap ℚ ℂ)))
  have hn : Nonempty (P.rootSet ℂ) :=
    Fintype.card_pos_iff.mp (hc.symm ▸ hi.natDegree_pos)
  have ht := Polynomial.Gal.galAction_isPretransitive P ℂ hi
  rw [← hc]
  exact ⟨fixedPointShare_mass P.Gal (P.rootSet ℂ),
    fixedPointShare_mean P.Gal (P.rootSet ℂ)⟩

end FormalDerivativeElementary
