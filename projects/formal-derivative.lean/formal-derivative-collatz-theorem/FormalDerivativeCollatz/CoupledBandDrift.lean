import FormalDerivativeCollatz.CoupledBandTime

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- Squaring before taking the binary length makes every odd step gain
    at least one level. Even steps cost exactly two levels. -/
def rankHeight (y : ℕ) := Nat.log 2 (y^2)

theorem rank_height_mono : Monotone rankHeight := by
  intro a b hab
  exact Nat.log_mono_right (Nat.pow_le_pow_left hab 2)

theorem rank_height_double {y : ℕ} (hy : 0 < y) :
    rankHeight (2*y) = rankHeight y + 2 := by
  unfold rankHeight
  have hlo := Nat.pow_log_le_self 2 (show y^2 ≠ 0 by positivity)
  have hhi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (y^2)
  rw [mul_pow]
  apply le_antisymm
  · apply Nat.le_of_lt_succ
    apply Nat.log_lt_of_lt_pow (by positivity)
    rw [show (Nat.log 2 (y^2)+2).succ = 2+(Nat.log 2 (y^2)+1) by omega, pow_add]
    exact Nat.mul_lt_mul_of_pos_left hhi (by decide)
  · have h : 2^(Nat.log 2 (y^2)+2) ≤ 2^2 * y^2 := by
      rw [add_comm, pow_add]
      exact Nat.mul_le_mul_left _ hlo
    have hh := Nat.log_mono_right (b := 2) h
    rwa [Nat.log_pow (by decide : 1 < 2)] at hh

theorem rank_height_step {y : ℕ} (hy : 0 < y) :
    (y%2 = 0 ∧ 2*shortcut y = y ∧ rankHeight y = rankHeight (shortcut y)+2) ∨
    (y%2 = 1 ∧ y < shortcut y ∧ shortcut y ≤ 2*y ∧
      rankHeight y < rankHeight (shortcut y) ∧ rankHeight (shortcut y) ≤ rankHeight y+2) := by
  have ht := twice_shortcut y
  rcases Nat.mod_two_eq_zero_or_one y with he | he
  · rw [he] at ht
    norm_num at ht
    have hh := rank_height_double (shortcut_pos hy)
    rw [ht] at hh
    exact Or.inl ⟨he,ht,hh⟩
  rw [he] at ht
  norm_num at ht
  have hs : shortcut y ≤ 2*y := by omega
  refine Or.inr ⟨he,by omega,hs,?_,(rank_height_mono hs).trans_eq (rank_height_double hy)⟩
  have hsq : 2*y^2 ≤ (shortcut y)^2 := by
    nlinarith only [congrArg (fun v : ℕ => v^2) ht, Nat.zero_le y, Nat.zero_le (y^2)]
  have h : 2^(rankHeight y+1) ≤ (shortcut y)^2 := by
    rw [pow_succ']
    exact (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (by positivity : y^2 ≠ 0))).trans hsq
  have hh := Nat.log_mono_right (b := 2) h
  rw [Nat.log_pow (by decide : 1 < 2)] at hh
  exact hh

/-- Distance from a moving factor-three band, with a charge for every
    exterior position, including positions in the same binary bin. -/
def rankGap (b y : ℕ) : ℕ :=
  if y < b then 1 + (rankHeight b - rankHeight y)
  else if 3*b ≤ y then 1 + (rankHeight y - rankHeight (3*b)) else 0

def rankOutside (b y : ℕ) : ℕ := if y < b ∨ 3*b ≤ y then 1 else 0

def rankInputError (b y : ℕ) : ℕ := if (y%2 = 0 ∧ y < 2*b) ∨ (y%2 = 1 ∧ 2*b ≤ y) then 1 else 0

def rankOutputError (b y : ℕ) : ℕ := if (y%2 = 0 ∧ 3*b ≤ y) ∨ (y%2 = 1 ∧ y < b) then 1 else 0

set_option maxHeartbeats 1000000 in
theorem rank_gap_step {b y : ℕ} (_hb : 0 < b) (hy : 0 < y) :
    rankOutside b y + rankGap b (shortcut y) ≤ rankGap b y + 4*rankInputError b y ∧
    rankOutside b y + rankGap b y ≤ rankGap b (shortcut y) + 4*rankOutputError b y := by
  have ht := twice_shortcut y
  have he := rank_height_step hy
  have h₁ : y < b → rankHeight y ≤ rankHeight b := fun h => rank_height_mono h.le
  have h₂ : b ≤ y → rankHeight b ≤ rankHeight y := fun h => rank_height_mono h
  have h₃ : y < 3*b → rankHeight y ≤ rankHeight (3*b) := fun h => rank_height_mono h.le
  have h₄ : 3*b ≤ y → rankHeight (3*b) ≤ rankHeight y := fun h => rank_height_mono h
  have h₅ : shortcut y < b → rankHeight (shortcut y) ≤ rankHeight b := fun h => rank_height_mono h.le
  have h₆ : 3*b ≤ shortcut y → rankHeight (3*b) ≤ rankHeight (shortcut y) := fun h => rank_height_mono h
  have h₇ : b ≤ shortcut y → rankHeight b ≤ rankHeight (shortcut y) := fun h => rank_height_mono h
  have h₈ : shortcut y < 3*b → rankHeight (shortcut y) ≤ rankHeight (3*b) := fun h => rank_height_mono h.le
  unfold rankOutside rankGap rankInputError rankOutputError
  rcases he with he|he <;> rw [he.1] at ht ⊢ <;> norm_num at ht ⊢ <;>
    split_ifs <;> omega

end FormalDerivativeCollatz.Coupling
