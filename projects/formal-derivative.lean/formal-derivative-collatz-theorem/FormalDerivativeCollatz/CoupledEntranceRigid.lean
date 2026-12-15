import FormalDerivativeCollatz.CoupledEntranceBlock

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Compare the source after its last two even inputs have been removed.
    The main path may have up to two even inputs if its offset stays small. -/
theorem entrance_rigid {n v r h s y F M : ℕ} (hv : v < n) (h₃ : 3^M ∣ n)
    (hr : h ≤ r) (he : 2^h*y = 3^r*n+F)
    (hl : 3^h ≤ F+2^h) (hu : F+2*2^r ≤ 2*3^r)
    (hm : shortcut^[s] v = y) : r+M < oddSteps s v := by
  have ha : 3^h*(n+1) ≤ 2^h*(y+1) := by
    have hp := Nat.mul_le_mul_right n (Nat.pow_le_pow_right (by decide : 0 < 3) hr)
    rw [Nat.mul_succ,Nat.mul_succ,he]
    omega
  have ht : h < s := by
    by_contra! hs
    exact hv.not_ge (exclude_shallow_source ha hs hm)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht.le
  by_contra! hq
  have hd : 3^oddSteps (h+k) v ∣ 3^r*n := by
    refine (pow_dvd_pow 3 hq).trans ?_
    rw [pow_add]
    exact mul_dvd_mul (dvd_refl _) h₃
  obtain ⟨c,hc⟩ := hd
  have hb := entrance_block_lower he hl hm hc
  have hs : 2^k*3^r < 3^oddSteps (h+k) v := by
    apply Nat.lt_of_mul_lt_mul_right (a := n)
    rw [mul_assoc,hc,mul_left_comm]
    exact Nat.mul_lt_mul_of_pos_left (hb.trans_lt hv) (by positivity)
  have hv' := (entrance_block_upper he hu hm hc hs).antisymm hb
  rw [hv',iterate_add_apply,shortcut_even_run] at hm
  have hc' := exclude_shallow_source ha (le_refl h) hm
  have := Nat.le_mul_of_pos_left c (Nat.two_pow_pos k)
  omega

theorem alternate_entrance_cost {n v t s M : ℕ} (hv : v < n) (h₃ : 3^M ∣ n)
    (ht : t+2 ≤ oddSteps (t+2) n+2)
    (hu : fineOffset (t+2) n+2*2^oddSteps (t+2) n ≤ 2*3^oddSteps (t+2) n)
    (hm : shortcut^[s] v = 4*shortcut^[t+2] n) :
    oddSteps (t+2) n + M < oddSteps (s+2) v := by
  let r := oddSteps (t+2) n
  have hr : t ≤ r := by unfold r; omega
  have hh (i : ℕ) (hi : t ≤ i) : 3^t+2^i ≤ 3^i+2^t := by
    induction i, hi using Nat.le_induction with
    | base => omega
    | succ i _ ih =>
      have := Nat.pow_le_pow_left (by decide : 2 ≤ 3) i
      rw [pow_succ' 2 i,pow_succ' 3 i]
      omega
  have hb : 3^t ≤ fineOffset (t+2) n + 2^t := by
    have := hh _ hr
    have h := offset_min (t+2) n
    unfold r at *
    omega
  have he := fine_affine (t+2) n
  rw [pow_add,mul_assoc,show (2:ℕ)^2 = 4 by decide] at he
  rw [(terminal_two_even hm).2.1]
  exact entrance_rigid hv h₃ hr he hb hu hm

end FormalDerivativeCollatz.Coupling
