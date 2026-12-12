import FormalDerivativeSzpiro.MarkedWittContact

/-! A section over the identity on the first coordinate cannot preserve
the second slot weight at two different nodes with degree at most p. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Polynomial
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {a : WittVector p (ZMod p)[X]}

theorem witt_line_coeff (ha : a.coeff 0 = X) :
    (wittSlope a).coeff (p-1) = 1 := by
  have hp := (Fact.out : Nat.Prime p).pos
  rw [wittSlope, ha, derivative_X, mul_one, coeff_add, coeff_derivative,
    ← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hp, ZMod.natCast_self,
    mul_zero, zero_add, coeff_X_pow_self]

variable {J : Type*} [Fintype J] {z : J → ZMod p} {c : J → WittVector p (ZMod p)}

theorem witt_line_budget (ha : a.coeff 0 = X) (hz : Function.Injective z)
    (h : ∀ j, wittContact a (c j) (z j) 1) :
    Fintype.card J * (p-1) ≤ max ((a.coeff 1).natDegree - 1) (p-1) := by
  have hn : wittSlope a ≠ 0 := fun he => by
    have hc := witt_line_coeff ha
    rw [he, coeff_zero] at hc
    exact zero_ne_one hc
  have hd := witt_contact_product hz h
  obtain ⟨hm,he⟩ := contact_degree z (fun _ => p * 1 - 1)
  have hl := he.symm.trans_le (hm.natDegree_le_of_dvd hn hd)
  simp only [mul_one, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hl
  refine hl.trans ?_
  rw [wittSlope, ha, derivative_X, mul_one]
  exact (natDegree_add_le _ _).trans
    (max_le_max (natDegree_derivative_le _) (natDegree_X_pow_le _))

theorem witt_line_cost (ha : a.coeff 0 = X) (hz : Function.Injective z)
    (h : ∀ j, wittContact a (c j) (z j) 1) (hn : 2 ≤ Fintype.card J) :
    Fintype.card J * (p-1) + 1 ≤ (a.coeff 1).natDegree := by
  have hp := (Fact.out : Nat.Prime p).one_lt
  have hl := witt_line_budget ha hz h
  have hs := Nat.mul_le_mul_right (p-1) hn
  omega

end FormalDerivative.Szpiro.FieldProfile.Line
