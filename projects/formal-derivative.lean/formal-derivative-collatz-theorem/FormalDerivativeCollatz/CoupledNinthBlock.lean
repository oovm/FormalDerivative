import FormalDerivativeCollatz.CoupledNinthSum

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem ninthSum_mod (m a b : ℕ) :
    ninthSum a ≡ ninthSum b [MOD 2^m] ↔ a ≡ b [MOD 2^m] := by
  have aux (x y : ℕ) (h : x ≤ y) :
      ninthSum x ≡ ninthSum y [MOD 2^m] ↔ x ≡ y [MOD 2^m] := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [ninthSum_add,Nat.modEq_iff_dvd' (Nat.le_add_right _ _),
      Nat.modEq_iff_dvd' (Nat.le_add_right _ _),Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
    have hc : Nat.Coprime (2^m) (9^x) := ((by decide : Nat.Coprime 2 9).pow_left m).pow_right x
    exact ⟨fun hd => (ninthSum_dvd m j).mp (hc.dvd_of_dvd_mul_left hd),
      fun hd => dvd_mul_of_dvd_right ((ninthSum_dvd m j).mpr hd) _⟩
  rcases le_total a b with h|h
  · exact aux a b h
  · exact ⟨fun e => ((aux b a h).mp e.symm).symm,fun e => ((aux b a h).mpr e.symm).symm⟩

theorem ninth_word_mod (m a b : ℕ) :
    inputWord m (ninthSum a) = inputWord m (ninthSum b) ↔ a ≡ b [MOD 2^m] :=
  inputWord_eq_iff.trans (ninthSum_mod m a b)

/-- Every consecutive block of indices gives each word exactly once. -/
theorem ninth_word_block (m b : ℕ) :
    Bijective (fun i : Fin (2^m) => inputWord m (ninthSum (b+i.val))) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,by simp⟩
  intro i j he
  have ht := (ninth_word_mod m (b+i.val) (b+j.val)).mp he
  exact Fin.ext ((Nat.ModEq.add_left_cancel' _ ht).eq_of_lt_of_lt i.isLt j.isLt)

end FormalDerivativeCollatz.Coupling
