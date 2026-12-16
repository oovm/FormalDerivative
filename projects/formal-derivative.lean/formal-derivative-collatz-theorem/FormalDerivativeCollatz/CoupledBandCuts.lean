import FormalDerivativeCollatz.CoupledBandPairs

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- A cut in input order: every retained odd input is below twice the
    band base and every retained even input is at least twice the base. -/
theorem band_input_cut {z : ℕ → ℕ} {n k : ℕ} (hp : ∀ i < n, 0 < z i)
    (hc : (bandPairs z n false).card < (k+1)*(k+1)) :
    ∃ b : ℕ, 0 < b ∧
      ((range n).filter fun i => z i % 2 = 0 ∧ z i < 2*b).card ≤ k ∧
      ((range n).filter fun i => z i % 2 = 1 ∧ 2*b ≤ z i).card ≤ k := by
  let O (b : ℕ) := (range n).filter fun i => z i % 2 = 1 ∧ 2*b ≤ z i
  have hex : ∃ b, (O (b+1)).card ≤ k := by
    let m := (range n).sup z
    have hz : O (m+1) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨hi,_,he⟩ := mem_filter.mp hi
      have hm : z i ≤ m := le_sup hi
      omega
    exact ⟨m,by rw [hz,card_empty]; omega⟩
  let a := Nat.find hex
  refine ⟨a+1,by omega,?_,Nat.find_spec hex⟩
  let E := (range n).filter fun i => z i % 2 = 0 ∧ z i < 2*(a+1)
  change E.card ≤ k
  by_cases ha : a = 0
  · have hz : E = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨hi,h₀,h₁⟩ := mem_filter.mp hi
      have := hp i (mem_range.mp hi)
      omega
    simp [hz]
  have ho : k < (O a).card := by
    have hm := Nat.find_min hex (show a-1 < Nat.find hex from Nat.sub_lt (by omega : 0 < a) (by decide))
    rw [Nat.sub_add_cancel (by omega : 1 ≤ a)] at hm
    omega
  have hr : E.card * (O a).card ≤ (bandPairs z n false).card := by
    rw [← card_product]
    apply card_le_card
    intro ij hij
    obtain ⟨hi,hj⟩ := mem_product.mp hij
    obtain ⟨hi,h₀,h₁⟩ := mem_filter.mp hi
    obtain ⟨hj,h₂,h₃⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,h₀,h₂,by simp; omega⟩
  by_contra! he
  exact (not_lt_of_ge ((Nat.mul_le_mul he ho).trans hr)) hc

/-- An independent cut in output order. Above the band correct inputs
    have to climb, and below it they have to fall. -/
theorem band_output_cut {z : ℕ → ℕ} {n k : ℕ}
    (hc : (bandPairs z n true).card < (k+1)*(k+1)) :
    ∃ b : ℕ, 0 < b ∧
      ((range n).filter fun i => z i % 2 = 0 ∧ 3*b ≤ z i).card ≤ k ∧
      ((range n).filter fun i => z i % 2 = 1 ∧ z i < b).card ≤ k := by
  let E (b : ℕ) := (range n).filter fun i => z i % 2 = 0 ∧ 3*b ≤ z i
  have hex : ∃ b, (E (b+1)).card ≤ k := by
    let m := (range n).sup z
    have hz : E (m+1) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨hi,_,he⟩ := mem_filter.mp hi
      have hm : z i ≤ m := le_sup hi
      omega
    exact ⟨m,by rw [hz,card_empty]; omega⟩
  let a := Nat.find hex
  refine ⟨a+1,by omega,Nat.find_spec hex,?_⟩
  let O := (range n).filter fun i => z i % 2 = 1 ∧ z i < a+1
  change O.card ≤ k
  by_cases ha : a = 0
  · have hz : O = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨_,h₀,h₁⟩ := mem_filter.mp hi
      omega
    simp [hz]
  have he : k < (E a).card := by
    have hm := Nat.find_min hex (show a-1 < Nat.find hex from Nat.sub_lt (by omega : 0 < a) (by decide))
    rw [Nat.sub_add_cancel (by omega : 1 ≤ a)] at hm
    omega
  have hr : (E a).card * O.card ≤ (bandPairs z n true).card := by
    rw [← card_product]
    apply card_le_card
    intro ij hij
    obtain ⟨hi,hj⟩ := mem_product.mp hij
    obtain ⟨hi,h₀,h₁⟩ := mem_filter.mp hi
    obtain ⟨hj,h₂,h₃⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,h₀,h₂,?_⟩
    have hu := twice_shortcut (z ij.1)
    have hv := twice_shortcut (z ij.2)
    rw [h₀] at hu
    rw [h₂] at hv
    simp only [ite_true,pow_zero,one_mul,add_zero,pow_one] at *
    omega
  by_contra! ho
  exact (not_lt_of_ge ((Nat.mul_le_mul he ho).trans hr)) hc

end FormalDerivativeCollatz.Coupling
