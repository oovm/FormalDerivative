import FormalDerivativeSzpiro.MarkedWittCartier

/-! Account for the first coordinate as well as the second. If their
weighted degrees are too small, both derivatives must vanish. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Polynomial
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

theorem witt_slope_degree (a : WittVector p (ZMod p)[X]) :
    (wittSlope a).natDegree ≤
      max (p * (a.coeff 0).natDegree) (a.coeff 1).natDegree - 1 := by
  unfold wittSlope
  apply (natDegree_add_le _ _).trans
  refine max_le ((natDegree_derivative_le _).trans
    (Nat.sub_le_sub_right (le_max_right _ _) 1)) ?_
  apply (natDegree_mul_le ..).trans
  rw [natDegree_pow]
  apply (Nat.add_le_add_left (natDegree_derivative_le _) _).trans
  apply le_trans _ (Nat.sub_le_sub_right (le_max_left _ _) 1)
  by_cases h0 : (a.coeff 0).natDegree = 0
  · simp [h0]
  have hp := (Fact.out : Nat.Prime p).pos
  have hle := Nat.le_mul_of_pos_left (a.coeff 0).natDegree hp
  rw [Nat.sub_mul, one_mul]
  omega

theorem witt_variable_budget {J : Type*} [Fintype J] {a : WittVector p (ZMod p)[X]}
    {c : J → WittVector p (ZMod p)} {z : J → ZMod p} {e : J → ℕ}
    (hz : Function.Injective z) (h : ∀ j, wittContact a (c j) (z j) (e j))
    (hn : derivative (a.coeff 0) ≠ 0 ∨ derivative (a.coeff 1) ≠ 0) :
    (∑ j, (p * e j - 1)) + 1 ≤ max (p * (a.coeff 0).natDegree) (a.coeff 1).natDegree := by
  have hw : wittSlope a ≠ 0 := by
    intro hw
    obtain ⟨hA,hB⟩ := (witt_slope_zero_iff a).mp hw
    exact hn.elim (· hA) (· hB)
  obtain ⟨hm,he⟩ := contact_degree z (fun j => p * e j - 1)
  have hl := he.symm.trans_le ((hm.natDegree_le_of_dvd hw
    (witt_contact_product hz h)).trans (witt_slope_degree a))
  have hp := (Fact.out : Nat.Prime p).pos
  have hpos : 0 < max (p * (a.coeff 0).natDegree) (a.coeff 1).natDegree := by
    rcases hn with hA|hB
    · exact lt_of_lt_of_le (Nat.mul_pos hp (Nat.pos_of_ne_zero fun h0 =>
        hA (derivative_of_natDegree_zero h0))) (le_max_left _ _)
    · exact lt_of_lt_of_le (Nat.pos_of_ne_zero fun h0 =>
        hB (derivative_of_natDegree_zero h0)) (le_max_right _ _)
  change (∑ j, (p * e j - 1)) ≤ _ at hl
  omega

end FormalDerivative.Szpiro.FieldProfile.Line
