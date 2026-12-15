import FormalDerivativeCollatz.CoupledBinaryWords
import FormalDerivativeCollatz.CoupledContactCriterion

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Read the parities of the inputs, excluding the endpoint. -/
def inputWord (m x : ℕ) (i : Fin m) : Fin 2 :=
  ⟨shortcut^[i.val] x % 2, Nat.mod_lt _ (by decide)⟩

theorem affine_word_bijective (m a b : ℕ) :
    Bijective (fun n : Fin (2^m) => inputWord m (a+3^b*n.val)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,by simp⟩
  intro x y he
  have ht : a+3^b*x.val ≡ a+3^b*y.val [MOD 2^m] :=
    parity_word_mod (fun i hi => congrArg Fin.val (congrFun he ⟨i,hi⟩))
  exact Fin.ext ((Nat.ModEq.cancel_left_of_coprime
    (((by decide : Nat.Coprime 2 3).pow_left m).pow_right b)
    (Nat.ModEq.add_left_cancel' _ ht)).eq_of_lt_of_lt x.isLt y.isLt)

theorem inputWord_lift (m x d : ℕ) : inputWord m (x+2^m*d) = inputWord m x := by
  funext i
  apply Fin.ext
  change shortcut^[i.val] (x+2^m*d) % 2 = shortcut^[i.val] x % 2
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le i.isLt
  have h : 2^m*d = 2^i.val*(2*(2^j*d)) := by
    rw [congrArg (fun k : ℕ => (2:ℕ)^k) hj,pow_add,pow_succ]
    ring
  rw [h,(shortcut_lift _ _ _).2,show 3^oddSteps i.val x*(2*(2^j*d)) =
    2*(3^oddSteps i.val x*(2^j*d)) by ring,Nat.add_mul_mod_self_left]

theorem complementary_count {x y m : ℕ}
    (h : ∀ i : Fin m, (inputWord m y i).val + (inputWord m x i).val = 1) :
    oddSteps m x + oddSteps m y = m := by
  have aux (k : ℕ) (hk : k ≤ m) : oddSteps k x + oddSteps k y = k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have ht : shortcut^[k] y % 2 + shortcut^[k] x % 2 = 1 := h ⟨k,hk⟩
      rw [oddSteps_succ,oddSteps_succ]
      have := ih (by omega)
      omega
  exact aux m le_rfl

end FormalDerivativeCollatz.Coupling
