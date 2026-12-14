import FormalDerivativeCollatz.HistoryRecord
import FormalDerivativeCollatz.HistoryLastStep

/-! A drop followed by recovery in the very next odd step is forced
to have exponents 2,1. In the coordinate x+7 every such pair costs
exactly three binary digits. -/

namespace FormalDerivativeCollatz

set_option autoImplicit false
set_option maxHeartbeats 850000

variable {x a : ℕ → ℕ}

def ReboundRun (x : ℕ → ℕ) (m N : ℕ) : Prop :=
  ∀ j < N, x (m+2*j+1) < x (m+2*j) ∧ x (m+2*j) ≤ x (m+2*j+2)

theorem rebound_pair (h : ∀ i, 2^a i*x (i+1) = 3*x i+1) (ho : ∀ i, Odd (x i))
    (m : ℕ) : (x (m+1) < x m ∧ x m ≤ x (m+2)) ↔ (a m = 2 ∧ a (m+1) = 1) := by
  have h1 := h m
  have h2 : 2^a (m+1)*x (m+2) = 3*x (m+1)+1 := h (m+1)
  have ha := (shortcut_odd_run (ho m) h1 (ho _)).1
  have hb := (shortcut_odd_run (ho (m+1)) h2 (ho _)).1
  have hv := Nat.odd_iff.mp (ho m)
  constructor
  · rintro ⟨hd,hr⟩
    have he : a (m+1) = 1 := by
      by_contra hn
      have hh := Nat.mul_le_mul_right (x (m+2))
        (Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ a (m+1) by omega))
      norm_num at hh
      omega
    rw [he,pow_one] at h2
    refine ⟨?_,he⟩
    by_cases hl : a m = 1
    · rw [hl,pow_one] at h1
      omega
    by_contra hn
    have hh := Nat.mul_le_mul_right (x (m+1))
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ a m by omega))
    norm_num at hh
    omega
  · rintro ⟨he,hf⟩
    rw [he,show (2:ℕ)^2 = 4 by decide] at h1
    rw [hf,pow_one] at h2
    have := Nat.odd_iff.mp (ho (m+2))
    omega

theorem rebound_digit (h : ∀ i, 2^a i*x (i+1) = 3*x i+1) (ho : ∀ i, Odd (x i))
    (m : ℕ) : (x (m+1) < x m ∧ x m ≤ x (m+2)) ↔ 16 ∣ x m+7 := by
  rw [rebound_pair h ho]
  have h1 := h m
  have h2 : 2^a (m+1)*x (m+2) = 3*x (m+1)+1 := h (m+1)
  have h3 := Nat.odd_iff.mp (ho (m+2))
  constructor
  · rintro ⟨he,hf⟩
    rw [he,show (2:ℕ)^2 = 4 by decide] at h1
    rw [hf,pow_one] at h2
    omega
  · intro hd
    have he : a m = 2 := by
      have := Nat.odd_iff.mp (ho (m+1))
      have ha := (shortcut_odd_run (ho m) h1 (ho _)).1
      by_cases hl : a m = 1
      · rw [hl,pow_one] at h1
        omega
      by_contra hn
      have hh : 8 ∣ 3*x m+1 := by
        rw [← h1]
        exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 3 ≤ a m by omega)) _
      omega
    refine ⟨he,?_⟩
    rw [he,show (2:ℕ)^2 = 4 by decide] at h1
    have hb := (shortcut_odd_run (ho (m+1)) h2 (ho _)).1
    by_contra hn
    have hh : 4 ∣ 3*x (m+1)+1 := by
      rw [← h2]
      exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 2 ≤ a (m+1) by omega)) _
    omega

theorem rebound_shift (h : ∀ i, 2^a i*x (i+1) = 3*x i+1) (ho : ∀ i, Odd (x i))
    {m : ℕ} (hp : x (m+1) < x m ∧ x m ≤ x (m+2)) :
    4*x (m+1) = 3*x m+1 ∧ 8*(x (m+2)+7) = 9*(x m+7) ∧ x m < x (m+2) := by
  obtain ⟨ha,hb⟩ := (rebound_pair h ho m).mp hp
  have h1 := h m
  have h2 : 2^a (m+1)*x (m+2) = 3*x (m+1)+1 := h (m+1)
  rw [ha,show (2:ℕ)^2 = 4 by decide] at h1
  rw [hb,pow_one] at h2
  omega

end FormalDerivativeCollatz
