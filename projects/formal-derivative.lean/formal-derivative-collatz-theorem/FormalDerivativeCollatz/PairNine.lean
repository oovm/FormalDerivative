import FormalDerivativeCollatz.PairCarry

/-! 公分子从最低时刻展开。模九看第一位，此时各位允许取到八，
而且不再要求总重受限。 -/

namespace FormalDerivativeCollatz

open Finset
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {c d y : ℕ → ℕ} {n : ℕ}

theorem pairNumerator_head (c : ℕ → ℕ) (n : ℕ) :
    pairNumerator c (n+1) =
      8^(n+1) * c 0 + 9 * pairNumerator (fun i => c (i+1)) n := by
  induction n with
  | zero => simp [pairNumerator]
  | succ n ih =>
    rw [pairNumerator, ih, pairNumerator, pow_succ 8 (n+1), pow_succ 9 n]
    ring

theorem pairNumerator_nine (hc : ∀ i < n, c i ≤ 8) (hd : ∀ i < n, d i ≤ 8)
    (he : pairNumerator c n = pairNumerator d n) : ∀ i < n, c i = d i := by
  induction n generalizing c d with
  | zero => simp
  | succ n ih =>
    rw [pairNumerator_head, pairNumerator_head] at he
    have hm : 8^(n+1) * c 0 ≡ 8^(n+1) * d 0 [MOD 9] := by
      have hh := congrArg (fun z : ℕ => z % 9) he
      simpa only [Nat.ModEq, Nat.add_mul_mod_self_left] using hh
    have h0 : c 0 = d 0 := by
      have hz := modEq_of_mul_left_cancel ((show Nat.Coprime 8 9 by decide).pow_left (n+1)) hm
      rw [Nat.ModEq, Nat.mod_eq_of_lt (show c 0 < 9 from Nat.lt_succ_of_le (hc 0 (by omega))),
        Nat.mod_eq_of_lt (show d 0 < 9 from Nat.lt_succ_of_le (hd 0 (by omega)))] at hz
      exact hz
    rw [h0] at he
    have ht := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 9) (Nat.add_left_cancel he)
    intro i hi
    cases i with
    | zero => exact h0
    | succ i =>
      exact ih (c := fun j => c (j+1)) (d := fun j => d (j+1))
        (fun j hj => hc _ (by omega)) (fun j hj => hd _ (by omega)) ht i (by omega)

/-- 无论总重多大，两个不同的表都不能永久取等。 -/
theorem PairSteps.equal_late (hy : PairSteps y) (h0 : 0 < y 0)
    (hc : ∀ i < n, c i ≤ 8) (hd : ∀ i < n, d i ≤ 8)
    {k : ℕ} (hk : min (pairNumerator c n) (pairNumerator d n) ≤ k)
    (he : shiftedTotal y c n k = shiftedTotal y d n k) : ∀ i < n, c i = d i := by
  apply pairNumerator_nine hc hd
  have hg := hy.growth h0 k
  rcases lt_trichotomy (pairNumerator c n) (pairNumerator d n) with h|h|h
  · exact ((hy.strict_of_height h (by omega)).ne he).elim
  · exact h
  · exact ((hy.strict_of_height h (by omega)).ne he.symm).elim

end FormalDerivativeCollatz
