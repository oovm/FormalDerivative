import FormalDerivativeSzpiro.MarkedSlotTail

/-! A translated term in a probe residual detects an actual nonzero
pairing, even when individual summands of a matrix product cancel. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open MvPolynomial

variable {I J R S : Type*} [Fintype J] {p : ℕ} [Fact p.Prime]

theorem slot_coeff_product {K : Type*} [Field K] (G : Matrix R J (MvPolynomial I K))
    (U : Matrix J S K) (r : R) (s : S) (a : I →₀ ℕ) :
    ((G * U.map (C (σ := I))) r s).coeff a = (G.map (fun P => P.coeff a) * U) r s := by
  have h (j : J) : (G r j * C (U j s)).coeff a = (G r j).coeff a * U j s := by
    rw [mul_comm,coeff_C_mul,mul_comm]
  simp [Matrix.mul_apply,h]

theorem slot_matrix_origin (G : Matrix R J (MvPolynomial (I × ℕ) (ZMod p)))
    (U : Matrix J S (ZMod p)) (r : R) (s : S) (v : ZMod p)
    (c : I → WittVector p (ZMod p)) {b : I × ℕ →₀ ℕ}
    (hb : b ∈ (slotShift c ((G * U.map (C (σ := I × ℕ))) r s - C v)).support)
    (hp : 0 < slotCost (fun i => p^i.2) b) :
    ∃ a : I × ℕ →₀ ℕ, (G.map (fun P => P.coeff a) * U) r s ≠ 0 ∧
      b ∈ (slotShift c (monomial a ((G.map (fun P => P.coeff a) * U) r s))).support ∧
      slotCost (fun i => p^i.2) b ≤ slotCost (fun i => p^i.2) a ∧
      slotCost (fun i => p^i.2 - 1) b ≤ slotCost (fun i => p^i.2 - 1) a ∧
      ∀ k, slotTail p k b ≤ slotTail p k a := by
  classical
  obtain ⟨a,ha,hb',hw,he,ht⟩ := slot_source_bounds hb
  have ha0 : a ≠ 0 := by
    intro h
    have hpos := hp.trans_le hw
    simp [h,slotCost] at hpos
  have eq : ((G * U.map (C (σ := I × ℕ))) r s - C v).coeff a =
      (G.map (fun P => P.coeff a) * U) r s := by
    rw [coeff_sub,slot_coeff_product,coeff_C,ite_eq_right (Ne.symm ha0),sub_zero]
  rw [eq] at hb'
  exact ⟨a,eq ▸ mem_support_iff.mp ha,hb',hw,he,ht⟩

end FormalDerivative.Szpiro.FieldProfile.Line
