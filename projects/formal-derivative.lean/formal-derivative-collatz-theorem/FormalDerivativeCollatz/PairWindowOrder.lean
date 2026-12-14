import FormalDerivativeCollatz.PairNine

/-! 窗口平移的等待时间只需与窗口长度成正比。逐位重数至多为八，
无需限制全表的总重，也不要求窗口之间不重叠。 -/

namespace FormalDerivativeCollatz

open Finset
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {c d y : ℕ → ℕ} {n k : ℕ}

theorem pairNumerator_bound (hc : ∀ i < n, c i ≤ 8) :
    pairNumerator c n < 64 * 9^n := by
  induction n with
  | zero => simp [pairNumerator]
  | succ n ih =>
    have ht := ih (fun i hi => hc i (by omega))
    have hu := Nat.mul_le_mul_right (9^n) (hc n (by omega))
    rw [pairNumerator, pow_succ' 9, Nat.mul_assoc 8 (c n)]
    omega

theorem PairSteps.grow_nineteen (hy : PairSteps y) (h0 : 0 < y 0) (j : ℕ) :
    9 * y j < y (j+19) := by
  have ht := (hy.sandwich j 19).1
  have hh := hy.growth h0 j
  have hu := Nat.mul_lt_mul_of_pos_right (by decide : 8^19 * 9 < 9^19)
    (by omega : 0 < y j)
  rw [Nat.mul_assoc] at hu
  exact Nat.lt_of_mul_lt_mul_left (hu.trans_le ht)

theorem PairSteps.lower_at (hy : PairSteps y) (h0 : 0 < y 0) (j : ℕ)
    (hj : 19*j ≤ k) : 9^j ≤ y k := by
  have hg (i : ℕ) : 9^i ≤ y (19*i) := by
    induction i with
    | zero => simpa using (Nat.succ_le_of_lt h0)
    | succ i ih =>
      rw [Nat.mul_succ 19 i, pow_succ' 9]
      exact (Nat.mul_le_mul_left 9 ih).trans (hy.grow_nineteen h0 _).le
  have hm : Monotone y := monotone_nat_of_le_succ fun i => by
    have := (hy i).1
    omega
  exact (hg j).trans (hm hj)

/-- 达到此时刻后，全部 9^n 份重数表同时按偏导和严格排序。 -/
theorem PairSteps.window_order (hy : PairSteps y) (h0 : 0 < y 0)
    (hc : ∀ i < n, c i ≤ 8) (hd : ∀ i < n, d i ≤ 8)
    (hk : 19*(n+2) ≤ k) :
    shiftedTotal y c n k < shiftedTotal y d n k ↔ pairNumerator c n < pairNumerator d n := by
  have hb (e : ℕ → ℕ) (he : ∀ i < n, e i ≤ 8) : pairNumerator e n < y k := by
    refine (pairNumerator_bound he).trans_le (le_trans ?_ (hy.lower_at h0 (n+2) hk))
    rw [Nat.add_comm n 2, pow_add]
    exact Nat.mul_le_mul_right _ (by decide)
  refine ⟨fun hl => ?_, fun hp => hy.strict_of_height hp (hb c hc)⟩
  rcases lt_trichotomy (pairNumerator c n) (pairNumerator d n) with hp|hp|hp
  · exact hp
  · have he := pairNumerator_nine hc hd hp
    apply False.elim
    apply hl.ne
    exact sum_congr rfl fun i hi => by rw [he i (mem_range.mp hi)]
  · exact (hl.not_ge (hy.strict_of_height hp (hb d hd)).le).elim

end FormalDerivativeCollatz
