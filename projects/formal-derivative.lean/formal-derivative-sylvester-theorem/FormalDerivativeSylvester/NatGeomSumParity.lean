import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

/-!
# 奇数底数的自然数几何和在 `2` 处的局部限制

记 `S(q,a)=∑_{j=0}^a q^j`。若 `q` 为奇数且 `S(q,a)≡2 (mod 4)`，
则 `S` 恰含一个因子 `2`。本文件证明此时必有 `q≡1 (mod 4)` 与
`a≡1 (mod 4)`，不涉及任何具体数域或理想类数。
-/

namespace FormalDerivativeSylvester

noncomputable section

/-- 自然数几何和。 -/
def natGeomSum (q a : ℕ) : ℕ := ∑ j ∈ Finset.range (a + 1), q ^ j

theorem natGeomSum_succ (q a : ℕ) :
    natGeomSum q (a + 1) = natGeomSum q a + q ^ (a + 1) := by
  unfold natGeomSum
  rw [show a + 1 + 1 = (a + 1) + 1 by omega, Finset.sum_range_succ]

private theorem pow_mod_two_eq_one {q j : ℕ} (hq : q % 2 = 1) : q ^ j % 2 = 1 := by
  rw [Nat.pow_mod, hq, Nat.one_pow, Nat.one_mod]

/-- 奇数底数时，`S(q,a)` 的奇偶只由项数决定。 -/
theorem natGeomSum_mod_two_of_odd {q : ℕ} (hq : q % 2 = 1) (a : ℕ) :
    natGeomSum q a % 2 = (a + 1) % 2 := by
  induction a with
  | zero => simp [natGeomSum]
  | succ a ih =>
    rw [natGeomSum_succ, Nat.add_mod, ih, pow_mod_two_eq_one hq]
    simp [Nat.add_mod]

private theorem pow_mod_four_eq_one {q j : ℕ} (hq : q % 4 = 1) : q ^ j % 4 = 1 := by
  rw [Nat.pow_mod, hq, Nat.one_pow, Nat.one_mod]

/-- `q≡1 (mod 4)` 时，每个幂都模四为一。 -/
theorem natGeomSum_mod_four_of_q_eq_one {q : ℕ} (hq : q % 4 = 1) (a : ℕ) :
    natGeomSum q a % 4 = (a + 1) % 4 := by
  induction a with
  | zero => simp [natGeomSum]
  | succ a ih =>
    rw [natGeomSum_succ, Nat.add_mod, ih, pow_mod_four_eq_one hq]
    simp [Nat.add_mod]

/-- 奇数项数的几何和配成 `(1+q)` 乘以偶数位置幂的和。 -/
theorem natGeomSum_odd_index_factor (q k : ℕ) :
    natGeomSum q (2 * k + 1) =
      (q + 1) * ∑ j ∈ Finset.range (k + 1), (q ^ 2) ^ j := by
  induction k with
  | zero =>
    simp [natGeomSum, Finset.sum_range_succ, Nat.pow_succ]
    omega
  | succ k ih =>
    have hrec : natGeomSum q (2 * k + 3) =
        natGeomSum q (2 * k + 1) + q ^ (2 * k + 2) + q ^ (2 * k + 3) := by
      rw [show 2 * k + 3 = (2 * k + 2) + 1 by omega, natGeomSum_succ,
        show 2 * k + 2 = (2 * k + 1) + 1 by omega, natGeomSum_succ]
    have hq2 : q ^ (2 * k + 2) = (q ^ 2) ^ (k + 1) := by
      rw [← pow_mul]
      ring
    have hq3 : q ^ (2 * k + 3) = q * (q ^ 2) ^ (k + 1) := by
      calc
        q ^ (2 * k + 3) = q ^ (2 * k + 2) * q := by
          rw [show 2 * k + 3 = (2 * k + 2) + 1 by omega, Nat.pow_succ]
        _ = (q ^ 2) ^ (k + 1) * q := by rw [hq2]
        _ = q * (q ^ 2) ^ (k + 1) := by ring
    rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega, hrec, ih, hq2, hq3]
    conv_rhs => rw [show k + 1 + 1 = (k + 1) + 1 by omega, Finset.sum_range_succ]
    ring

/-- `q≡3 (mod 4)` 且 `a` 为奇数时，`4∣S(q,a)`。 -/
theorem four_dvd_natGeomSum_of_q_eq_three_and_odd
    {q a : ℕ} (hq : q % 4 = 3) (ha : Odd a) : 4 ∣ natGeomSum q a := by
  obtain ⟨k, hk⟩ := ha
  rw [hk, natGeomSum_odd_index_factor]
  have hq4 : 4 ∣ q + 1 := by omega
  exact dvd_mul_of_dvd_left hq4 _

/-- **Euler 形的局部模四判据。** 若奇数 `q` 的几何和模四为二，
则 `q≡a≡1 (mod 4)`。 -/
theorem q_mod_four_eq_one_and_a_mod_four_eq_one_of_natGeomSum_mod_four_two
    {q a : ℕ} (hqodd : q % 2 = 1) (hS : natGeomSum q a % 4 = 2) :
    q % 4 = 1 ∧ a % 4 = 1 := by
  have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
  have hS2 : natGeomSum q a % 2 = 0 := by omega
  have haodd : Odd a := by
    by_contra hno
    have heven : Even a := Nat.not_odd_iff_even.mp hno
    obtain ⟨k, hk⟩ := heven
    rw [hk] at hS2
    rw [natGeomSum_mod_two_of_odd hqodd] at hS2
    omega
  rcases hq4 with hq1 | hq3
  · refine ⟨hq1, ?_⟩
    rw [natGeomSum_mod_four_of_q_eq_one hq1] at hS
    omega
  · have hdvd := four_dvd_natGeomSum_of_q_eq_three_and_odd hq3 haodd
    have hzero : natGeomSum q a % 4 = 0 := Nat.mod_eq_zero_of_dvd hdvd
    omega

end

end FormalDerivativeSylvester
