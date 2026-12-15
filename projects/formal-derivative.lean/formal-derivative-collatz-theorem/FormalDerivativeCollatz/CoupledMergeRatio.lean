import FormalDerivativeCollatz.CoupledMergePairs
import FormalDerivativeCollatz.ShortcutEnvelope

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- If two close inputs meet at unequal times, their powers of two and three
    must agree within the original width plus the entire additive envelope. -/
theorem merge_ratio {x y X W k l m : ℕ} (hx : X ≤ x) (hy : X ≤ y)
    (hx' : x ≤ X+W) (hy' : y ≤ X+W) (hl : l ≤ k) (hm : m ≤ k)
    (he : shortcut^[l] x = shortcut^[m] y) :
    (3^oddSteps l x * 2^m)*X < (3^oddSteps m y * 2^l)*(X+W+2^k) ∧
    (3^oddSteps m y * 2^l)*X < (3^oddSteps l x * 2^m)*(X+W+2^k) := by
  have aux (u t : ℕ) (hu : X ≤ u) (hu' : u ≤ X+W) (ht : t ≤ k) :
      3^oddSteps t u * X ≤ 2^t*shortcut^[t] u ∧
      2^t*shortcut^[t] u < 3^oddSteps t u * (X+W+2^k) := by
    exact ⟨(Nat.mul_le_mul_left _ hu).trans (side_envelope u t),
      (shortcut_affine_upper t u).trans_le (Nat.mul_le_mul_left _
        (Nat.add_le_add hu' (Nat.pow_le_pow_right (by decide : 0 < 2) ht)))⟩
  obtain ⟨ha,hb⟩ := aux x l hx hx' hl
  obtain ⟨hc,hd⟩ := aux y m hy hy' hm
  rw [he] at ha hb
  constructor
  · have h₁ := Nat.mul_le_mul_left (2^m) ha
    have h₂ := Nat.mul_lt_mul_of_pos_left hd (show 0 < 2^l by positivity)
    linarith only [h₁,h₂]
  · have h₁ := Nat.mul_le_mul_left (2^l) hc
    have h₂ := Nat.mul_lt_mul_of_pos_left hb (show 0 < 2^m by positivity)
    linarith only [h₁,h₂]

theorem same_time_separate {x d k l : ℕ} (hd : 0 < d) (hl : l ≤ k) :
    shortcut^[l] x < shortcut^[l] (x+2^k*d) := by
  rw [(row_prefix_shift x d k l hl).2]
  exact Nat.lt_add_of_pos_right (by positivity)

end FormalDerivativeCollatz.Coupling
