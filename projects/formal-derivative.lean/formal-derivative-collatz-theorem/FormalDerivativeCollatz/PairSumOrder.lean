import FormalDerivativeCollatz.PairSumBounds

/-! 先从公分子模八逐次恢复各位，再比较实际短和式。
恢复只用逐位界；沿同一轨道传播才使用两边各自的总重界。 -/

namespace FormalDerivativeCollatz

open Finset Function
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {y c d : ℕ → ℕ} {n : ℕ}

theorem pairNumerator_mod (c : ℕ → ℕ) (n : ℕ) : pairNumerator c n % 8 = 0 := by
  cases n <;> simp [pairNumerator, Nat.add_mod, Nat.mul_mod]

theorem pairNumerator_digits (hc : ∀ i < n, c i < 8) (hd : ∀ i < n, d i < 8)
    (he : pairNumerator c n = pairNumerator d n) : ∀ i < n, c i = d i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht : pairNumerator c n + c n * 9^n = pairNumerator d n + d n * 9^n := by
      rw [pairNumerator, pairNumerator, Nat.mul_assoc 8 (c n), Nat.mul_assoc 8 (d n),
        ← Nat.mul_add, ← Nat.mul_add] at he
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8) he
    have hp : 9^n % 8 = 1 := by rw [Nat.pow_mod]; norm_num
    have hn : c n = d n := by
      have hm := congrArg (fun z : ℕ => z % 8) ht
      change (pairNumerator c n + c n * 9^n) % 8 = (pairNumerator d n + d n * 9^n) % 8 at hm
      rw [Nat.add_mod, Nat.add_mod (pairNumerator d n), pairNumerator_mod, pairNumerator_mod,
        Nat.mul_mod, Nat.mul_mod (d n), hp] at hm
      simpa [Nat.mod_eq_of_lt (hc n (by omega)), Nat.mod_eq_of_lt (hd n (by omega))] using hm
    rw [hn] at ht
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hlt
    · exact hn
    · exact ih (fun j hj => hc j (by omega)) (fun j hj => hd j (by omega))
        (Nat.add_right_cancel ht) i hlt

theorem pairNumerator_short_inj (hc : (∑ i ∈ range n, c i) < 8)
    (hd : (∑ i ∈ range n, d i) < 8) (he : pairNumerator c n = pairNumerator d n) :
    ∀ i < n, c i = d i := by
  apply pairNumerator_digits _ _ he
  · intro i hi
    exact lt_of_le_of_lt (single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)) hc
  · intro i hi
    exact lt_of_le_of_lt (single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)) hd

theorem PairSteps.unique_sum (hy : PairSteps y) (h0 : 0 < y 0)
    (hc : (∑ i ∈ range n, c i) < 8) (hd : (∑ i ∈ range n, d i) < 8)
    (he : shiftedTotal y c n 0 = shiftedTotal y d n 0) :
    ∀ i < n, c i = d i :=
  pairNumerator_short_inj hc hd (hy.numerator_eq h0 hc hd he)

theorem PairSteps.short_order (hy : PairSteps y) (h0 : 0 < y 0)
    (hc : (∑ i ∈ range n, c i) < 8) (hd : (∑ i ∈ range n, d i) < 8) :
    shiftedTotal y c n 0 < shiftedTotal y d n 0 ↔ pairNumerator c n < pairNumerator d n := by
  constructor
  · intro hl
    refine lt_of_le_of_ne (hy.numerator_le h0 fun k => (hy.propagate_lt hc hl k).le) ?_
    intro he
    have hh := pairNumerator_short_inj hc hd he
    apply hl.ne
    exact sum_congr rfl fun i hi => by rw [hh i (mem_range.mp hi)]
  · intro hl
    rcases lt_trichotomy (shiftedTotal y c n 0) (shiftedTotal y d n 0) with h|h|h
    · exact h
    · exact (hl.ne (hy.numerator_eq h0 hc hd h)).elim
    · exact (hl.not_ge (hy.numerator_le h0 fun k => (hy.propagate_lt hd h k).le)).elim

end FormalDerivativeCollatz
