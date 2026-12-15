import FormalDerivativeCollatz.CoupledNinthOrbits

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable def ninthIndex (m x : ℕ) : ℕ :=
  ((ninth_word_block m 0).surjective (inputWord m x)).choose.val

theorem ninthIndex_spec (m x : ℕ) :
    ninthIndex m x < 2^m ∧ inputWord m (ninthSum (ninthIndex m x)) = inputWord m x := by
  unfold ninthIndex
  refine ⟨Fin.isLt _,?_⟩
  simpa only [zero_add] using ((ninth_word_block m 0).surjective (inputWord m x)).choose_spec

theorem ninthIndex_iff (m x a : ℕ) :
    inputWord m (ninthSum a) = inputWord m x ↔ a % 2^m = ninthIndex m x := by
  have h := ninth_word_mod m a (ninthIndex m x)
  rwa [(ninthIndex_spec m x).2,Nat.ModEq,Nat.mod_eq_of_lt (ninthIndex_spec m x).1] at h

theorem ninthIndex_lift {m n : ℕ} (h : m ≤ n) (x : ℕ) :
    ninthIndex n x % 2^m = ninthIndex m x := by
  apply (ninthIndex_iff m x _).mp
  exact inputWord_eq_iff.mpr (Nat.ModEq.of_dvd (pow_dvd_pow 2 h)
    (inputWord_eq_iff.mp (ninthIndex_spec n x).2))

theorem ninthIndex_step (m x : ℕ) :
    ninthIndex (m+1) x = ninthIndex m x ∨ ninthIndex (m+1) x = ninthIndex m x+2^m := by
  have hp := (ninthIndex_spec (m+1) x).1
  rw [pow_succ] at hp
  have he := ninthIndex_lift (show m ≤ m+1 by omega) x
  by_cases h : ninthIndex (m+1) x < 2^m
  · exact Or.inl ((Nat.mod_eq_of_lt h).symm.trans he)
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega : ninthIndex (m+1) x-2^m < 2^m)] at he
    omega

end FormalDerivativeCollatz.Coupling
