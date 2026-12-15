import FormalDerivativeCollatz.CoupledPeakWord
import FormalDerivativeCollatz.ShortcutEnvelope

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem shifted_word_lift {w : ℕ} (hw : 0 < w) (A m d : ℕ) :
    inputWord m (3^A*(w+2^m*d)-1) = inputWord m (3^A*w-1) := by
  have hp : 0 < 3^A*w := by positivity
  rw [mul_add,mul_left_comm (3^A) (2^m),show 3^A*w+2^m*(3^A*d)-1 = 3^A*w-1+2^m*(3^A*d) by omega,
    inputWord_lift]

/-- Offset the parity cost of the first block by its bitwise complement. -/
theorem balanced_word (A m : ℕ) (f : Fin m → Fin 2) :
    ∃ w : ℕ, 0 < w ∧ 3 ∣ w ∧ w ≤ 3*2^(2*m) ∧
      inputWord m (3^A*w-1) = f ∧ oddSteps (2*m) w = m := by
  obtain ⟨n,hn⟩ := (affine_word_bijective m (3^(A+1)-1) (A+1)).2 f
  let x := 3*(1+n.val)
  have hx : 0 < x := by unfold x; positivity
  have h₁ : inputWord m (3^A*x-1) = f := by
    change inputWord m (3^(A+1)-1+3^(A+1)*n.val) = f at hn
    have he : 3^A*x = 3^(A+1)+3^(A+1)*n.val := by unfold x; ring
    rw [he,show 3^(A+1)+3^(A+1)*n.val-1 = 3^(A+1)-1+3^(A+1)*n.val by
      have : 0 < (3:ℕ)^(A+1) := by positivity
      omega,hn]
  let g := fun i : Fin m => (⟨1-(inputWord m x i).val,by omega⟩ : Fin 2)
  obtain ⟨t,ht⟩ := (affine_word_bijective m (shortcut^[m] x) (oddSteps m x+1)).2 g
  let w := x+2^m*(3*t.val)
  have hxw : inputWord m w = inputWord m x := inputWord_lift _ _ _
  have htw : inputWord m (shortcut^[m] w) = g := by
    unfold w
    rw [(shortcut_lift _ _ _).2,← mul_assoc,← pow_succ]
    exact ht
  refine ⟨w,by unfold w; omega,?_,?_,(shifted_word_lift hx A m _).trans h₁,?_⟩
  · unfold w x
    rw [mul_left_comm (2^m)]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _)
  · rw [two_mul,pow_add]
    have := Nat.mul_le_mul_left (2^m) (show t.val+1 ≤ 2^m from t.isLt)
    have := n.isLt
    unfold w x
    nlinarith
  · rw [two_mul,oddSteps_concat]
    apply complementary_count
    intro i
    rw [htw,hxw]
    change 1-(inputWord m x i).val+(inputWord m x i).val = 1
    omega

end FormalDerivativeCollatz.Coupling
