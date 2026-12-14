import FormalDerivativeCollatz.OutsideLag
import FormalDerivativeCollatz.OddClock
import FormalDerivativeCollatz.FineSpacing

/-! Moving the origin to -1 turns every odd shortcut into multiplication
by 3/2. The same factor bounds every other path, including mixed ones. -/

namespace FormalDerivativeCollatz

open Function
set_option autoImplicit false
set_option maxHeartbeats 700000

theorem odd_shift_run {x u k : ℕ} (hx : x+1 = 2^k*u) :
    shortcut^[k] x + 1 = 3^k*u := by
  induction k generalizing x u with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ',mul_assoc] at hx
    have hs : shortcut x + 1 = 2^k*(3*u) := by
      rw [mul_left_comm]
      unfold shortcut
      split <;> omega
    rw [iterate_succ_apply,ih hs,pow_succ,mul_assoc]

theorem odd_shift_prefix {x i k : ℕ} (hd : 2^k ∣ x+1) (hi : i ≤ k) :
    2^i * (shortcut^[i] x + 1) = 3^i * (x+1) := by
  obtain ⟨u,hu⟩ := dvd_trans (pow_dvd_pow 2 hi) hd
  rw [odd_shift_run hu,hu,mul_left_comm]

theorem exclude_shallow_source {n z v j r : ℕ}
    (h : 3^r * (n+1) ≤ 2^r * (z+1)) (hj : j ≤ r)
    (he : shortcut^[j] v = z) : n ≤ v := by
  have hh : 3^j * (n+1) ≤ 2^j * (z+1) := by
    induction r, hj using Nat.le_induction with
    | base => exact h
    | succ r _ ih =>
      apply ih
      rw [pow_succ',pow_succ',mul_assoc,mul_assoc] at h
      omega
  have ht := fine_height_shift v j
  rw [he] at ht
  have := Nat.le_of_mul_le_mul_left (hh.trans ht) (by positivity)
  omega

/-- Read a competing input off a single orbit value, with no later target assumed. -/
theorem odd_source_of_height {n z r : ℕ} (hr : 0 < r)
    (hd : 3^r ∣ z+1) (hh : 2^r*(z+1) < 3^r*(n+1)) :
    ∃ v, 0 < v ∧ v < n ∧ shortcut^[r] v = z := by
  obtain ⟨u,hu⟩ := hd
  have hp : 0 < u := Nat.pos_of_ne_zero (by intro he; simp [he] at hu)
  have h2 : 2 ≤ 2^r := Nat.pow_le_pow_right (by decide : 0 < 2) hr
  have hpos := h2.trans (Nat.le_mul_of_pos_right _ hp)
  rw [hu,mul_left_comm] at hh
  have ht := Nat.lt_of_mul_lt_mul_left hh
  refine ⟨2^r*u-1,by omega,by omega,?_⟩
  have he := odd_shift_run (show 2^r*u-1+1 = 2^r*u by omega)
  omega

theorem plateau_odd_source_bound {k d i r : ℕ}
    (hs : firstOutside (k+d) = firstOutside k) (hi : i ≤ r+d) (hk : r ≤ k)
    (hr : 0 < r) (hd : 3^r ∣ shortcut^[i] (firstOutside k)+1) :
    3^r*(firstOutside k+1) ≤ 2^r*(shortcut^[i] (firstOutside k)+1) := by
  by_contra! hh
  obtain ⟨v,hv,hl,he⟩ := odd_source_of_height hr hd hh
  exact hl.not_ge (plateau_excludes_smaller hs hi hk hv he.symm)

end FormalDerivativeCollatz
