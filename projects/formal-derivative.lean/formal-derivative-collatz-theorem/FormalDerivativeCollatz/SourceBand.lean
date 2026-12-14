import FormalDerivativeCollatz.SourceRigidity

/-! Along an odd step, shifted height and ternary divisibility
advance in lockstep. Locate the first genuinely new short source. -/

namespace FormalDerivativeCollatz

open Function
set_option autoImplicit false
set_option maxHeartbeats 800000

def SourceBand (n z r : ℕ) : Prop :=
  3^r * (n+1) ≤ 2^r * (z+1) ∧
  2^(r+1) * (z+1) < 3^(r+1) * (n+1) ∧ 3^(r+1) ∣ z+1

theorem sourceBand_odd_iff {x n r : ℕ} (hx : x%2 = 1) :
    SourceBand n (shortcut x) (r+1) ↔ SourceBand n x r := by
  have hs : 2 * (shortcut x + 1) = 3 * (x + 1) := by
    rw [shortcut]; split <;> omega
  have hb (d : ℕ) : 3^(d+1) * (n+1) ≤ 2^(d+1) * (shortcut x+1) ↔
      3^d * (n+1) ≤ 2^d * (x+1) := by
    rw [pow_succ' 3, pow_succ 2, mul_assoc, mul_assoc, hs, mul_left_comm (2^d) 3]
    omega
  have hd : 3^(r+1+1) ∣ shortcut x+1 ↔ 3^(r+1) ∣ x+1 := by
    constructor
    · intro h
      have ht := dvd_mul_of_dvd_right h 2
      rw [hs, pow_succ' 3 (r+1)] at ht
      exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) ht
    · intro h
      apply ((show Nat.Coprime 3 2 by decide).pow_left (r+1+1)).dvd_of_dvd_mul_left
      rw [hs, pow_succ' 3 (r+1)]
      exact Nat.mul_dvd_mul_left 3 h
  unfold SourceBand
  rw [hb r, hd, ← not_le, hb (r+1), not_le]

/-- We only need the preceding state to have no certificate and to
lie above the floor. No assumption on the orbit after the contact. -/
theorem new_source_after_two_halvings {n i r : ℕ} (hn : 0 < n)
    (hfloor : n ≤ shortcut^[i] n) (hprev : ∀ s, ¬ SourceBand n (shortcut^[i] n) s)
    (h : SourceBand n (shortcut^[i+1] n) r) :
    ∃ u, i = u+1 ∧ shortcut^[u] n = 4 * shortcut^[i+1] n := by
  have hz : shortcut^[i+1] n % 3 = 2 := by
    have hd := dvd_trans (pow_dvd_pow 3 (show 1 ≤ r+1 by omega)) h.2.2
    rw [pow_one] at hd
    omega
  have ht : n ≤ shortcut^[i+1] n :=
    exclude_shallow_source h.1 (Nat.zero_le r) (show shortcut^[0] (shortcut^[i+1] n) = _ from rfl)
  have he : shortcut^[i] n = 2 * shortcut^[i+1] n := by
    rw [iterate_succ_apply'] at h ⊢
    rcases Nat.mod_two_eq_zero_or_one (shortcut^[i] n) with hp|hp
    · rw [shortcut]; split <;> omega
    cases r with
    | zero =>
      have hu := h.2.1
      rw [pow_one,pow_one,shortcut] at hu
      split at hu <;> omega
    | succ s => exact (hprev s ((sourceBand_odd_iff hp).mp h)).elim
  cases i with
  | zero => rw [iterate_zero_apply] at he; omega
  | succ u =>
    refine ⟨u,rfl,?_⟩
    rw [iterate_succ_apply' shortcut u n,shortcut] at he
    split at he <;> omega

theorem SourceBand.record_jump {k i r : ℕ}
    (h : SourceBand (firstOutside k) (shortcut^[i] (firstOutside k)) r) :
    r+1 < i ∧ r+1 < k ∧ firstOutside k < firstOutside (k+(i-(r+1))) :=
  short_source_forces_jump h.1 h.2.1 h.2.2

end FormalDerivativeCollatz
