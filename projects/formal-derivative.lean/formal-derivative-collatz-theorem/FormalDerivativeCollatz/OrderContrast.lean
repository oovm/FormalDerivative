import FormalDerivativeCollatz.FiniteFork
import FormalDerivativeCollatz.OrderCompanion

/-! A single explicit schedule separates bounded real companions and
finite integer realizability from a common positive integer start. -/

namespace FormalDerivativeCollatz

open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem orderWord_exit {k : ℕ} (hk : 3 ≤ k) :
    orderWord (2^k-1) = 1 + k%2 := by
  have hp := Nat.two_pow_pos k
  have hd : 8 ∣ 2^k := pow_dvd_pow 2 hk
  unfold orderWord
  rw [Nat.sub_add_cancel hp,ite_eq_left (Nat.mod_eq_zero_of_dvd hd),
    Nat.prime_two.factorization_pow,Finsupp.single_eq_same]

theorem orderWord_input_height {k n : ℕ} (hk : 3 ≤ k) (hn : Odd n)
    (h : Realizes (branchBlock orderWord 0 (2^k+2^k)) n) :
    4^(2^k) < 3^(2^k)*(n+1) := by
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  let r := 2^k-1
  have hr : r+1 = 2^k := by unfold r; omega
  have he (t : ℕ) (ht : t < r) : orderWord t = orderWord (r+1+t) := by
    rw [hr]; exact orderWord_prefix_copy hk (by omega)
  have hd : orderWord r ≠ orderWord (r+1+r) := by
    have hh : r+1+r = 2^(k+1)-1 := by rw [pow_succ]; omega
    rw [hh,orderWord_exit (by omega : 3 ≤ k+1)]
    unfold r
    rw [orderWord_exit hk]; omega
  have hh := finite_fork_height orderWord_pos hn (by omega : 0 < r)
    (by rw [hr]; exact h) he hd
  rw [hr] at hh
  have hl : r ≤ (branchBlock orderWord 0 r).sum := by
    rw [branchBlock_sum_zero]
    calc
      _ = ∑ _i ∈ range r, 1 := by simp
      _ ≤ _ := sum_le_sum (fun i _ => orderWord_pos i)
  have hu := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2^k ≤
    (branchBlock orderWord 0 r).sum+1 by omega)
  apply lt_of_le_of_lt _ hh
  rw [show (4:ℕ) = 2*2 by decide,mul_pow]
  exact Nat.mul_le_mul_left _ hu

theorem orderWord_no_common_start (n : ℕ) : ¬ CommonStart orderWord n := by
  intro hc
  obtain ⟨x,hx,_,ho⟩ := (commonStart_iff_orbit orderWord_pos n).mp hc
  have hn : Odd n := hx ▸ ho 0
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt ((n:ℝ)+1) (by norm_num : (1:ℝ) < 4/3)
  let k := j+3
  have hjk : j ≤ 2^k := by
    have hh : k < 2^k := Nat.lt_two_pow_self
    exact le_trans (by unfold k; omega : j ≤ k) hh.le
  have hu := hj.trans_le (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4/3) hjk)
  rw [div_pow,lt_div_iff₀ (by positivity),mul_comm] at hu
  have hb : 3^(2^k)*(n+1) < 4^(2^k) := by exact_mod_cast hu
  exact (not_lt_of_ge hb.le) (orderWord_input_height (by unfold k; omega : 3 ≤ k) hn
    ((commonStart_iff_every_prefix orderWord_pos n).mp hc _))

theorem orderWord_contrast :
    (∀ r, ∃ n : ℕ, Odd n ∧ Realizes (branchBlock orderWord 0 r) n) ∧
    (∀ n : ℕ, ∃ r, ¬ Realizes (branchBlock orderWord 0 r) n) ∧
    ∃ c, MinusCompanion orderWord c ∧ (∀ i, 1 ≤ c i ∧ c i ≤ 7/4) ∧
      (∀ d, MinusCompanion orderWord d → ∀ i, c i ≤ d i) ∧
      ∀ i r : ℕ, 4 ≤ r → 1 ≤ (3^r:ℝ)^2 * |c i - c (i+r)| := by
  refine ⟨positive_prefix_realized orderWord_pos,fun n => ?_,orderWord_least_companion⟩
  exact not_forall.mp fun h =>
    orderWord_no_common_start n ((commonStart_iff_every_prefix orderWord_pos n).mpr h)

end FormalDerivativeCollatz
