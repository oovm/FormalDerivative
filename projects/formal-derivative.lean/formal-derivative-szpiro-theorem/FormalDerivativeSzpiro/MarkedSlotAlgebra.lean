import FormalDerivativeSzpiro.MarkedSlotCost
import Mathlib.Data.Finsupp.Weight

/-! The same support bound works before and after reduction. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open MvPolynomial Finset
open scoped Classical Pointwise

variable {I J A : Type*} [CommRing A] {w : I → ℕ} {D E : ℕ}
variable {F G : MvPolynomial I A}

theorem slot_cost_weight (w : I → ℕ) (a : I →₀ ℕ) :
    slotCost w a = Finsupp.weight w a := by
  simp only [slotCost,Finsupp.weight_apply,Finsupp.sum,smul_eq_mul,mul_comm]

theorem slotCap.const (c : A) : slotCap w D (C c) := by
  intro a ha
  by_cases hc : c = 0
  · simp [hc] at ha
  · simp [support_C,hc] at ha
    simp [ha,slotCost]

theorem slotCap.var [Nontrivial A] (i : I) : slotCap w (w i) (X i : MvPolynomial I A) := by
  intro a ha
  rw [support_X,mem_singleton] at ha
  rw [ha,slot_cost_weight,Finsupp.weight_single,one_smul]

theorem slotCap.add (hF : slotCap w D F) (hG : slotCap w D G) : slotCap w D (F+G) := by
  intro a ha
  exact (mem_union.mp (support_add ha)).elim (hF a) (hG a)

theorem slotCap.sub (hF : slotCap w D F) (hG : slotCap w D G) : slotCap w D (F-G) := by
  intro a ha
  by_cases hf : a ∈ F.support
  · exact hF a hf
  by_cases hg : a ∈ G.support
  · exact hG a hg
  exact False.elim (mem_support_iff.mp ha (by
    rw [coeff_sub,notMem_support_iff.mp hf,notMem_support_iff.mp hg,sub_zero]))

theorem slotCap.mul (hF : slotCap w D F) (hG : slotCap w E G) : slotCap w (D+E) (F*G) := by
  intro a ha
  obtain ⟨b,hb,c,hc,rfl⟩ := Finset.mem_add.mp (support_mul F G ha)
  rw [slot_cost_weight,map_add,← slot_cost_weight,← slot_cost_weight]
  exact Nat.add_le_add (hF b hb) (hG c hc)

theorem slotCap.pow (hF : slotCap w D F) (n : ℕ) : slotCap w (D*n) (F^n) := by
  induction n with
  | zero =>
    rw [pow_zero,← map_one (C : A →+* MvPolynomial I A)]
    exact slotCap.const _
  | succ n ih =>
    rw [pow_succ,Nat.mul_succ]
    exact ih.mul hF

theorem slotCap.sum (s : Finset J) (f : J → MvPolynomial I A)
    (h : ∀ j ∈ s, slotCap w D (f j)) : slotCap w D (∑ j ∈ s, f j) := by
  induction s using Finset.induction_on with
  | empty => simp [slotCap]
  | @insert j s hj ih =>
    rw [sum_insert hj]
    exact (h j (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

end FormalDerivative.Szpiro.FieldProfile.Line
