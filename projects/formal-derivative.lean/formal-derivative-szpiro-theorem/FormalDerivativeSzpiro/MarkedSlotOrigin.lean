import FormalDerivativeSzpiro.MarkedSlotTail
import FormalDerivativeSzpiro.MarkedSlotWitness

/-! The short translated term must be paid for by an actual term
of the original pair. The constant normalization cannot be its source. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open MvPolynomial

variable {I : Type*} {p n R L : ℕ} [Fact p.Prime]
variable {c : Fin n → I → WittVector p (ZMod p)} {u v : Fin n → ZMod p}
variable {P Q : MvPolynomial (I × ℕ) (ZMod p)} {t : Fin n}

theorem slot_test_origin
    (hh : slotTests c u v P Q t (slotHigh (fun i => p^i.2) R))
    (hl : ¬ slotTests c u v P Q t (slotLossCap (fun i => p^i.2) R L)) :
    ∃ (j : Fin n) (F : MvPolynomial (I × ℕ) (ZMod p)) (a b : I × ℕ →₀ ℕ),
      (F = C (u j)*P - C (v j)*Q ∨ (j = t ∧ F = C (v t)*Q - 1)) ∧
      a ∈ F.support ∧ (a ∈ P.support ∨ a ∈ Q.support) ∧
      b ∈ (slotShift (c j) F).support ∧
      b ∈ (slotShift (c j) (monomial a (F.coeff a))).support ∧
      (∑ i ∈ b.support, b i) + L ≤ R ∧ R < slotCost (fun i => p^i.2) b ∧
      L < slotCost (fun i => p^i.2 - 1) b ∧
      slotCost (fun i => p^i.2 - 1) b ≤ slotCost (fun i => p^i.2 - 1) a ∧
      ∀ k, slotTail p k b ≤ slotTail p k a := by
  classical
  obtain ⟨G,hG,b,hb,he,hw,hx⟩ := slot_test_witness hh hl
  have hpre : ∃ (j : Fin n) (F : MvPolynomial (I × ℕ) (ZMod p)),
      (F = C (u j)*P - C (v j)*Q ∨ (j = t ∧ F = C (v t)*Q - 1)) ∧
      G = slotShift (c j) F := by
    rcases hG with ⟨j,hj⟩|ht
    · exact ⟨j,_,Or.inl rfl,hj⟩
    · exact ⟨t,_,Or.inr ⟨rfl,rfl⟩,ht⟩
  obtain ⟨j,F,hF,rfl⟩ := hpre
  obtain ⟨a,ha,hcon,hW,hE,hT⟩ := slot_source_bounds hb
  refine ⟨j,F,a,b,hF,ha,?_,hb,hcon,he,hw,hx,hE,hT⟩
  have ha0 : a ≠ 0 := by
    intro h
    have hpos := hw.trans_le hW
    simp [h,slotCost] at hpos
  by_contra! h
  have hp := notMem_support_iff.mp h.1
  have hq := notMem_support_iff.mp h.2
  apply mem_support_iff.mp ha
  rcases hF with rfl|⟨_,rfl⟩
  · rw [coeff_sub,coeff_C_mul,coeff_C_mul,hp,hq,mul_zero,mul_zero,sub_zero]
  · simp [coeff_sub,coeff_C_mul,hq,coeff_one,ha0,Ne.symm ha0]

end FormalDerivative.Szpiro.FieldProfile.Line
