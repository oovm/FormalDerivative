import FormalDerivativeSzpiro.MarkedSlotBatch

/-! Locate the actual nonzero monomial. An unrelated term of high
ordinary degree cannot witness the failure of a short contact test. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line

variable {I K : Type*} [Field K] {p n R L : ℕ} [Fact p.Prime]

theorem slot_test_witness {c : Fin n → I → WittVector p K} {u v : Fin n → K}
    {P Q : MvPolynomial (I × ℕ) K} {t : Fin n}
    (hh : slotTests c u v P Q t (slotHigh (fun i => p^i.2) R))
    (hl : ¬ slotTests c u v P Q t (slotLossCap (fun i => p^i.2) R L)) :
    ∃ F : MvPolynomial (I × ℕ) K,
      ((∃ j, F = slotShift (c j) (MvPolynomial.C (u j)*P - MvPolynomial.C (v j)*Q)) ∨
        F = slotShift (c t) (MvPolynomial.C (v t)*Q - 1)) ∧
      ∃ a ∈ F.support, (∑ i ∈ a.support, a i) + L ≤ R ∧ R < slotCost (fun i => p^i.2) a ∧
        L < slotCost (fun i => p^i.2 - 1) a := by
  classical
  have bad : ∃ F : MvPolynomial (I × ℕ) K,
      ((∃ j, F = slotShift (c j) (MvPolynomial.C (u j)*P - MvPolynomial.C (v j)*Q)) ∨
        F = slotShift (c t) (MvPolynomial.C (v t)*Q - 1)) ∧
      slotHigh (fun i => p^i.2) R F ∧ ¬ slotLossCap (fun i => p^i.2) R L F := by
    unfold slotTests at hl
    rcases not_and_or.mp hl with h|h
    · obtain ⟨j,hj⟩ := not_forall.mp h
      exact ⟨_,Or.inl ⟨j,rfl⟩,hh.1 j,hj⟩
    · exact ⟨_,Or.inr rfl,hh.2,h⟩
  obtain ⟨F,hF,hw,hb⟩ := bad
  unfold slotLossCap at hb
  push Not at hb
  obtain ⟨a,ha,he,hc⟩ := hb
  exact ⟨F,hF,a,ha,he,hw a ha,hc⟩

end FormalDerivative.Szpiro.FieldProfile.Line
