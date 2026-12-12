import FormalDerivativeSzpiro.MarkedSlotShift

/-! Prescribe the first slots, interpolate all higher slots at the same
nodes. No condition on their carries or their position is required. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Polynomial Finset
open scoped Classical

variable {I K : Type*} [Field K] {p n : ℕ} [Fact p.Prime]

theorem slot_interpolate {z : Fin n → K} (hz : Function.Injective z) (hn : n-1 ≤ p)
    {c : Fin n → I → WittVector p K} {b : I → K[X]}
    (hb : ∀ j i, eval (z j) (b i) = (c j i).coeff 0) :
    ∃ a : I → WittVector p K[X], (∀ j i, WittVector.map (evalRingHom (z j)) (a i) = c j i) ∧
      (∀ i, (a i).coeff 0 = b i) ∧
      ∀ i k, ((a i).coeff (k+1)).natDegree ≤ p^(k+1) := by
  let v (i : I) (k : ℕ) := Lagrange.interpolate univ z (fun j => (c j i).coeff k)
  let a (i : I) := WittVector.mk p (fun k => if k = 0 then b i else v i k)
  refine ⟨a,?_,fun i => by simp [a],?_⟩
  · intro j i
    apply WittVector.ext
    intro k
    rw [WittVector.map_coeff,coe_evalRingHom]
    cases k with
    | zero => simpa only [a,WittVector.coeff_mk,ite_true] using hb j i
    | succ k =>
      simp only [a,WittVector.coeff_mk,Nat.succ_ne_zero,ite_false,v]
      exact Lagrange.eval_interpolate_at_node _ hz.injOn (mem_univ j)
  · intro i k
    simp only [a,WittVector.coeff_mk,Nat.succ_ne_zero,ite_false,v]
    apply (natDegree_le_of_degree_le (Lagrange.degree_interpolate_le _ hz.injOn)).trans
    rw [card_univ,Fintype.card_fin,pow_succ]
    exact hn.trans (le_mul_of_one_le_left (Nat.zero_le p)
      (Nat.succ_le_of_lt (pow_pos (Fact.out : Nat.Prime p).pos _)))

end FormalDerivative.Szpiro.FieldProfile.Line
