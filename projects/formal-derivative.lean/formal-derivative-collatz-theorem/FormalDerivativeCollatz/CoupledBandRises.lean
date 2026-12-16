import FormalDerivativeCollatz.CoupledBandReturn

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- Count the upward crossings, without charging downward crossings. -/
def bandRises (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => bandRises x i +
      if Nat.log 3 (shortcut^[i] x) < Nat.log 3 (shortcut^[i+1] x) then 1 else 0

/-- Total mistakes of the single leading-digit rule. -/
def bandMistakes (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => bandMistakes x i +
      if Nat.log 3 (shortcut^[i] x) = Nat.log 3 (shortcut^[i+1] x) then 0 else 1

theorem band_rises_mono (x : ℕ) : Monotone (bandRises x) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [bandRises]
  omega

/-- The same rise count controls both the maximum height and the
    number of changes. This identity includes the initial level. -/
theorem band_rise_identity {x : ℕ} (hx : 0 < x) (n : ℕ) :
    Nat.log 3 (shortcut^[n] x) + bandMistakes x n = Nat.log 3 x + 2*bandRises x n := by
  induction n with
  | zero => simp [bandMistakes,bandRises]
  | succ i ih =>
    have he := band_lead_balance (shortcut_pos_iterate hx i)
    rw [bandMistakes,bandRises,iterate_succ_apply']
    split_ifs at * <;> omega

/-- In a prefix without a rise, the ternary level is nonincreasing. -/
theorem band_no_rise {x n : ℕ} (h : bandRises x n = 0) :
    AntitoneOn (fun i => Nat.log 3 (shortcut^[i] x)) (Set.Iic n) := by
  intro i _ j hj hij
  change j ≤ n at hj
  change Nat.log 3 (shortcut^[j] x) ≤ Nat.log 3 (shortcut^[i] x)
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ t ht ih =>
    have hm := band_rises_mono x hj
    rw [h,bandRises] at hm
    have he := ih (by omega)
    split at hm <;> omega

/-- Every closed positive path avoiding one has an upward crossing,
    regardless of its period and the size of its minimum. -/
theorem band_rise_on_return {x n : ℕ} (hx : 0 < x) (hn : 0 < n)
    (he : shortcut^[n] x = x) (ha : ∀ i < n, shortcut^[i] x ≠ 1) :
    0 < bandRises x n := by
  by_contra! h
  have hm := band_no_rise (Nat.eq_zero_of_le_zero h)
  have hh (i : ℕ) (hi : i < n) :
      3^Nat.log 3 x ≤ shortcut^[i] x ∧ shortcut^[i] x ≤ 3*3^Nat.log 3 x := by
    have hl := hm (Set.mem_Iic.mpr hi.le) (Set.mem_Iic.mpr (le_refl n)) hi.le
    have hu := hm (Set.mem_Iic.mpr (Nat.zero_le n)) (Set.mem_Iic.mpr hi.le) (Nat.zero_le i)
    simp only [he,iterate_zero_apply] at hl hu
    have heq := le_antisymm hu hl
    have hb := Nat.pow_log_le_self 3 (shortcut_pos_iterate hx i).ne'
    have ht := Nat.lt_pow_succ_log_self (by decide : 1 < 3) (shortcut^[i] x)
    rw [heq] at hb ht
    rw [pow_succ] at ht
    omega
  obtain ⟨i,hi,hi'⟩ := band_return_hits hx hn he hh
  exact ha i hi hi'

end FormalDerivativeCollatz.Coupling
