import FormalDerivativeCollatz.OddSource

/-! A positive even step cancels at least one odd step in shifted height.
At a first contact, the two orientations have different costs. -/

namespace FormalDerivativeCollatz

open Function
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem shifted_path_dichotomy {v : ℕ} (hv : 0 < v) (j : ℕ) :
    2^j * (shortcut^[j] v + 1) = 3^j * (v+1) ∨
    9 * (2^j * (shortcut^[j] v + 1)) ≤ 4 * (3^j * (v+1)) := by
  induction j with
  | zero => left; simp
  | succ j ih =>
    rw [iterate_succ_apply', pow_succ 2, pow_succ' 3, mul_assoc, mul_assoc]
    by_cases he : shortcut^[j] v % 2 = 0
    · right
      have hp := shortcut_pos_iterate hv j
      have hs : 3 * (shortcut (shortcut^[j] v) + 1) ≤ 2 * (shortcut^[j] v + 1) := by
        simp only [shortcut, he, ↓reduceIte]
        omega
      have ht := Nat.mul_le_mul_left (2^j) hs
      rw [mul_left_comm, mul_left_comm (2^j) 2] at ht
      have hh := fine_height_shift v j
      rw [mul_left_comm (2^j) 2]
      omega
    · have hs : 2 * (shortcut (shortcut^[j] v) + 1) = 3 * (shortcut^[j] v + 1) := by
        simp only [shortcut, he, ↓reduceIte]
        omega
      rw [hs, mul_left_comm (2^j) 3]
      rcases ih with h|h
      · exact Or.inl (by rw [h])
      · right; omega

/-- In the two shortest possible slots, every smaller source has the
exact all-odd multiplier. The divisibility test is therefore necessary. -/
theorem short_source_rigid {n z r j v : ℕ}
    (hl : 3^r * (n+1) ≤ 2^r * (z+1)) (hj : j ≤ r+2)
    (hv : 0 < v) (hn : v < n) (he : shortcut^[j] v = z) :
    r < j ∧ 2^j * (z+1) = 3^j * (v+1) ∧ 3^j ∣ z+1 := by
  have hr : r < j := lt_of_not_ge fun h => hn.not_ge (exclude_shallow_source hl h he)
  have hd := shifted_path_dichotomy hv j
  rw [he] at hd
  have eq : 2^j * (z+1) = 3^j * (v+1) := by
    rcases hd with h|h
    · exact h
    have lt := (Nat.mul_lt_mul_of_pos_left (show v+1 < n+1 by omega)
      (by positivity : 0 < 3^r)).trans_le hl
    rcases (show j = r+1 ∨ j = r+2 by omega) with rfl|rfl <;>
      simp only [pow_succ', mul_assoc] at h <;> omega
  refine ⟨hr,eq,?_⟩
  exact (((show Nat.Coprime 3 2 by decide).pow_left j).pow_right j).dvd_of_dvd_mul_left
    ⟨v+1,eq⟩

theorem short_source_iff {n z r : ℕ}
    (hl : 3^r * (n+1) ≤ 2^r * (z+1))
    (hu : 2^(r+1) * (z+1) < 3^(r+1) * (n+1)) :
    (∃ v j : ℕ, 0 < v ∧ v < n ∧ j ≤ r+2 ∧ shortcut^[j] v = z) ↔
      3^(r+1) ∣ z+1 := by
  constructor
  · rintro ⟨v,j,hv,hn,hj,he⟩
    obtain ⟨hr,_,hd⟩ := short_source_rigid hl hj hv hn he
    exact dvd_trans (pow_dvd_pow 3 hr) hd
  · intro hd
    obtain ⟨v,hv,hn,he⟩ := odd_source_of_height (Nat.succ_pos r) hd hu
    exact ⟨v,r+1,hv,hn,by omega,he⟩

/-- When the main path enters through the odd predecessor, the other
predecessor is 2z, which itself has only the even predecessor 4z. -/
theorem even_entry_cost {n z r j v : ℕ}
    (hl : 3^r * (n+1) ≤ 2^r * (z+1)) (hz : z % 3 = 2) (hp : 2 < n)
    (hn : v < n) (he : shortcut^[j] v = 2*z) : r+6 ≤ j+1 := by
  have hnz := exclude_shallow_source hl (Nat.zero_le r)
    (show shortcut^[0] z = z from rfl)
  cases j with
  | zero => rw [iterate_zero_apply] at he; omega
  | succ j =>
    rw [iterate_succ_apply'] at he
    have h4 : shortcut^[j] v = 4*z := by
      rw [shortcut] at he
      split at he <;> omega
    have hb : 3^(r+3) * (n+1) ≤ 2^(r+3) * (4*z+1) := by
      rw [pow_add, pow_add, mul_right_comm, mul_right_comm (2^r)]
      have hh := Nat.mul_le_mul_left (2^r) (show (z+1)*3^3 ≤ (4*z+1)*2^3 by omega)
      rw [← mul_assoc, ← mul_assoc] at hh
      exact (Nat.mul_le_mul_right _ hl).trans hh
    by_contra! h
    exact hn.not_ge (exclude_shallow_source hb (by omega) h4)

/-- An observed high contact forces a strict jump by the indicated
horizon, without assuming a future visit to 4 by the current record. -/
theorem short_source_forces_jump {k i r : ℕ}
    (hl : 3^r * (firstOutside k+1) ≤ 2^r * (shortcut^[i] (firstOutside k)+1))
    (hu : 2^(r+1) * (shortcut^[i] (firstOutside k)+1) < 3^(r+1) * (firstOutside k+1))
    (hd : 3^(r+1) ∣ shortcut^[i] (firstOutside k)+1) :
    r+1 < i ∧ r+1 < k ∧ firstOutside k < firstOutside (k+(i-(r+1))) := by
  obtain ⟨v,hv,hn,he⟩ := odd_source_of_height (Nat.succ_pos r) hd hu
  have hz := exclude_shallow_source hl (Nat.zero_le r)
    (show shortcut^[0] (shortcut^[i] (firstOutside k)) = _ from rfl)
  have hk : r+1 < k := by
    by_contra! h
    have ht := below_firstOutside hv (hn.trans_le (firstOutside_mono h))
    rw [he] at ht
    have := firstOutside_gt_two k
    omega
  have hi : r+1 < i := by
    by_contra! h
    exact hn.not_ge (plateau_excludes_smaller (k := k) (r := 0) rfl
      (by omega : i ≤ r+1+0) hk.le hv he.symm)
  refine ⟨hi,hk,(outside_lag_iff _ _).mpr ⟨v,r+1,hv,hn,hk.le,?_⟩⟩
  rw [Nat.add_sub_of_le hi.le]
  exact he.symm

/-- Extending the two-slot test by even one step would be false.
Both predecessors at the meeting are different. -/
theorem third_slot_mixed_witness :
    3^4 * (167+1 : ℕ) ≤ 2^4 * (911+1) ∧
    2^5 * (911+1 : ℕ) < 3^5 * (167+1) ∧ ¬ 3^5 ∣ (911+1 : ℕ) ∧
    shortcut^[14] 167 = 1822 ∧ shortcut^[6] 159 = 607 ∧
    shortcut^[15] 167 = 911 ∧ shortcut^[7] 159 = 911 := by
  decide +kernel

end FormalDerivativeCollatz
