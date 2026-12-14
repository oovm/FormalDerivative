import FormalDerivativeCollatz.CompanionTriple
import FormalDerivativeCollatz.BlockCount

/-! The same division word cannot repeat from two distinct inputs
inside a window that is shorter than its binary separation. -/

namespace FormalDerivativeCollatz

set_option autoImplicit false
set_option maxHeartbeats 800000

theorem MinusCompanion.triple_height_gap {a x : ℕ → ℕ} {c : ℕ → ℝ}
    (hc : MinusCompanion a c)
    (h : ∀ i, 2^a i * x (i+1) = 3*x i+1) (ho : ∀ i, Odd (x i))
    {i r : ℕ} (hr : 0 < r) (hb : 3^r * (x i+1) ≤ 2 * 4^r) :
    1 ≤ (3^r : ℝ)^2 * (|c i-c (i+r)| + |c (i+r)-c (i+r+r)|) := by
  by_contra! hd
  have he := hc.three_point_repeat h ho hr hd
  have hinj := (escape_iff_companion h ho).mpr ⟨c,hc⟩
  have hne : x i ≠ x (i+r) := fun e => (show i ≠ i+r by omega) (hinj e)
  have bound (j : ℕ) (hj : j ≤ r) : x (i+j) < 2^(r+1) := by
    have hs := shifted_orbit_envelope (fun t => x (i+t)) (fun t => a (i+t))
      (fun t => h (i+t)) (fun t => ho (i+t)) r j hj
    change 2^r * (x (i+j)+1) ≤ 3^r * (x i+1) at hs
    refine Nat.lt_of_mul_lt_mul_left (show 2^r * _ < 2^r * _ from ?_)
    have eq : 2^r * 2^(r+1) = 2 * 4^r := by
      rw [pow_succ,show (4:ℕ) = 2*2 from rfl,mul_pow]
      ring
    rw [eq]
    exact lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (Nat.two_pow_pos r)) (hs.trans hb)
  rcases lt_or_gt_of_ne hne with hl|hl
  · obtain ⟨hg,hs⟩ := branchBlock_separation x a h ho hr he hl
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ hs)
    have := bound r le_rfl
    omega
  · obtain ⟨hg,hs⟩ := branchBlock_separation x a h ho hr he.symm hl
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ hs)
    have hzero : x i < 2^(r+1) := by simpa using bound 0 (Nat.zero_le r)
    omega

end FormalDerivativeCollatz
