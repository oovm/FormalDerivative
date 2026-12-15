import FormalDerivativeCollatz.CoupledLateStop

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The inverse square of the input derivative, with its denominator cleared. -/
def evenCost (j n : ℕ) := 9^(j-oddSteps j n)

theorem cost_triple (j n : ℕ) : evenCost j n * (3^oddSteps j n)^2 = 9^j := by
  have h : oddSteps j n ≤ j := by
    induction j with
    | zero => simp [oddSteps]
    | succ j ih => rw [oddSteps_succ]; omega
  unfold evenCost
  rw [← pow_mul,mul_comm (oddSteps j n),pow_mul,show 3^2 = 9 by decide,← pow_add,
    Nat.sub_add_cancel h]

theorem evenCost_pair (j n : ℕ) :
    evenCost (j+1) n + evenCost (j+1) (2^j+n) = 10 * evenCost j n := by
  have h : oddSteps j n ≤ j := by
    induction j with
    | zero => simp [oddSteps]
    | succ j ih => rw [oddSteps_succ]; omega
  have he : j+1 - oddSteps j n = j-oddSteps j n+1 := by omega
  unfold evenCost
  rcases complementary_lifts j n with ⟨ha,hb⟩|⟨ha,hb⟩ <;>
    rw [ha,hb,he,Nat.add_sub_add_right,pow_succ] <;> ring

theorem evenCost_sum (j : ℕ) : ∑ n ∈ range (2^j), evenCost j n = 10^j := by
  induction j with
  | zero => simp [evenCost]
  | succ j ih =>
    rw [pow_succ 2 j,mul_two,sum_range_add,← sum_add_distrib]
    simp_rw [evenCost_pair]
    rw [← mul_sum,ih,pow_succ']

theorem evenCost_blocks (j b : ℕ) :
    ∑ n ∈ range (b*2^j), evenCost j n = b*10^j := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.succ_mul,sum_range_add,ih,Nat.succ_mul]
    congr 1
    refine Eq.trans ?_ (evenCost_sum j)
    apply sum_congr rfl
    intro n _
    unfold evenCost
    rw [add_comm,mul_comm b,(shortcut_lift j n b).1]

theorem early_drop_cost {n X H j : ℕ} (hn : X ≤ n) (hh : shortcut^[j] n ≤ H) :
    9^j * X^2 ≤ evenCost j n * (2^j * H)^2 := by
  have h := ((Nat.mul_le_mul_left (3^oddSteps j n) hn).trans
    (side_envelope n j)).trans (Nat.mul_le_mul_left _ hh)
  have ht := Nat.mul_le_mul_left (evenCost j n) (Nat.pow_le_pow_left h 2)
  rw [mul_pow,← mul_assoc,cost_triple] at ht
  exact ht

theorem early_drop_count (S : Finset ℕ) (j X H b : ℕ)
    (hs : S ⊆ range (b*2^j)) (hlo : ∀ n ∈ S, X ≤ n) (hhi : ∀ n ∈ S, shortcut^[j] n ≤ H) :
    S.card * (9^j * X^2) ≤ b*10^j * (2^j*H)^2 := by
  have h := sum_le_sum (s := S) (fun n hn => early_drop_cost (hlo n hn) (hhi n hn))
  rw [sum_const,smul_eq_mul,← sum_mul] at h
  refine h.trans (Nat.mul_le_mul_right _ ?_)
  rw [← evenCost_blocks]
  exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)

theorem early_drop_margin : 20^21 < 2^25*9^21 := by decide

end FormalDerivativeCollatz.Coupling
