import FormalDerivativeCollatz.DigitPair

/-! 检验二进制数位奇偶词是否会被固定平移的稀疏错位判据排除。
奇平移把相等的中间两位送到互补的一对；偶平移的每个错位复制两次。 -/

namespace FormalDerivativeCollatz

open Finset Function
set_option autoImplicit false
set_option maxHeartbeats 700000


theorem digitPair_double_defects (d r : ℕ) :
    shiftDefects digitPair (2*d) (2*r) = 2 * shiftDefects digitPair d r := by
  unfold shiftDefects
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 2*r.succ = 2*r+1+1 by omega, sum_range_succ, sum_range_succ, ih,
      sum_range_succ (fun i => if digitPair i = digitPair (d+i) then 0 else 1)]
    rw [show 2*d+(2*r+1) = 2*(d+r)+1 by omega, ← Nat.mul_add 2 d r,
      digitPair_odd, digitPair_odd, digitPair_even, digitPair_even]
    have := digitPair_range r
    have := digitPair_range (d+r)
    split_ifs <;> omega

theorem digitPair_odd_defects (b k : ℕ) :
    k ≤ shiftDefects digitPair (2*b+1) (4*k) := by
  unfold shiftDefects
  induction k with
  | zero => simp
  | succ k ih =>
    have hm : digitPair (4*k+1) = digitPair (4*k+2) := by
      rw [show 4*k+1 = 2*(2*k)+1 by omega, show 4*k+2 = 2*(2*k+1) by omega,
        digitPair_odd, digitPair_even, digitPair_even, digitPair_odd]
    have hn : digitPair (2*b+1+(4*k+1)) ≠ digitPair (2*b+1+(4*k+2)) := by
      rw [show 2*b+1+(4*k+1) = 2*(b+2*k+1) by omega,
        show 2*b+1+(4*k+2) = 2*(b+2*k+1)+1 by omega, digitPair_even, digitPair_odd]
      have := digitPair_range (b+2*k+1)
      omega
    rw [show 4*k.succ = 4*k+1+1+1+1 by omega,
      sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ]
    split_ifs <;> omega

/-- 对每个固定正平移，错位的下密度至少四分之一。 -/
theorem digitPair_linear_defects {d : ℕ} (hd : 0 < d) (r : ℕ) :
    r+1 ≤ 4 * (shiftDefects digitPair d r + d) := by
  have mono (s i j : ℕ) (hij : i ≤ j) :
      shiftDefects digitPair s i ≤ shiftDefects digitPair s j :=
    sum_le_sum_of_subset (range_mono hij)
  induction d using Nat.strong_induction_on generalizing r with
  | ind d ih =>
    rcases Nat.even_or_odd d with ⟨b,hb⟩|⟨b,hb⟩
    · have he := ih b (by omega) (by omega) (r/2)
      have hm := mono (2*b) (2*(r/2)) r (by omega)
      rw [digitPair_double_defects] at hm
      rw [show d = 2*b by omega]
      omega
    · have hm := (digitPair_odd_defects b (r/4)).trans
        (mono (2*b+1) (4*(r/4)) r (by omega))
      rw [hb]
      omega

end FormalDerivativeCollatz
