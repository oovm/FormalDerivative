import FormalDerivativeCollatz.HistorySection

/-! A record needs enough elapsed time for its own history window.
An upper bound at any one time supplies this for all later records. -/

namespace FormalDerivativeCollatz

set_option autoImplicit false
set_option maxHeartbeats 850000

variable {x a : ℕ → ℕ}

theorem history_time_bound (h : ∀ i, 2^a i*x (i+1) = 3*x i+1)
    {m : ℕ} (hm : x m < 3^(m+1)) {t : ℕ} (ht : m ≤ t) : x t < 3^(t+1) := by
  induction t, ht using Nat.le_induction with
  | base => exact hm
  | succ t ht ih =>
    have he := h t
    have ha := Nat.one_le_pow (a t) 2 (by decide)
    have hh := Nat.mul_le_mul_right (x (t+1)) ha
    rw [pow_succ 3 (t+1)]
    omega

theorem history_record (h : ∀ i, 2^a i*x (i+1) = 3*x i+1) (ho : ∀ i, Odd (x i))
    {m t : ℕ} (hm : x m < 3^(m+1)) (ht : m ≤ t)
    (hr : ∀ j < t, x j ≤ x t) : HistoryPeak (x t) := by
  by_cases he : x t = 1
  · exact Or.inl he
  have hodd := Nat.odd_iff.mp (ho t)
  obtain ⟨p,hl,hu⟩ := peak_height_index (show 2 ≤ x t by omega)
  have hb := history_time_bound h hm ht
  have hi : 5*p ≤ t := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 3) (show t+1 ≤ 5*p by omega)
    omega
  refine Or.inr ⟨p,hl,hu,capped_at_time h ho hi hl le_rfl ?_⟩
  intro j hj
  exact Nat.lt_succ_of_le (hr _ (by omega))

theorem history_first_recovery (h : ∀ i, 2^a i*x (i+1) = 3*x i+1) (ho : ∀ i, Odd (x i))
    {m t : ℕ} (hm : x m < 3^(m+1)) (ht : m < t)
    (hr : ∀ j < t, x j ≤ x m) (hy : x m ≤ x t) :
    HistoryPeak (x t) ∧ 2*x t ≤ 3*x m+1 := by
  refine ⟨history_record h ho hm ht.le (fun j hj => (hr j hj).trans hy),?_⟩
  let j := t-1
  have hj : j+1 = t := by unfold j; omega
  have he := h j
  rw [hj] at he
  have ha : 0 < a j := by
    by_contra! hz
    rw [show a j = 0 by omega,pow_zero,one_mul] at he
    have := Nat.odd_iff.mp (ho t)
    have := Nat.odd_iff.mp (ho j)
    omega
  have h2 := Nat.mul_le_mul_right (x t)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ a j from ha))
  have := hr j (by omega)
  rw [pow_one] at h2
  omega

end FormalDerivativeCollatz
