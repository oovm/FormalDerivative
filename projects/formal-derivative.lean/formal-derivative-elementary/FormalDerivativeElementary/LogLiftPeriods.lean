module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Int.Interval
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

public section

/-! Finite logarithmic lifts and the extra period needed to close the boundary list. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped Classical

/-- The candidate periods cover a half-open interval. The boundary list
also includes the initial cut of the next period. -/
@[expose] def liftPeriods (n : ℕ) := Finset.Ico (-(n:ℤ)) (n:ℤ)
@[expose] def edgePeriods (n : ℕ) := Finset.Icc (-(n:ℤ)) (n:ℤ)

theorem liftPeriods_card (n : ℕ) : (liftPeriods n).card = 2*n := by
  rw [liftPeriods,Int.card_Ico]
  omega

theorem edgePeriods_card (n : ℕ) : (edgePeriods n).card = 2*n+1 := by
  rw [edgePeriods,Int.card_Icc]
  omega

theorem liftPeriods_cover {L z : ℝ} {n : ℕ} (hL : 0 < L) (hn : 0 < n)
    (hz : |z| ≤ n*L/2) :
    ∃ k ∈ liftPeriods n, k ∈ edgePeriods n ∧ k+1 ∈ edgePeriods n ∧
      z - k*L ∈ Set.Ico 0 L := by
  let k := ⌊z/L⌋
  have hl : (k:ℝ)*L ≤ z := (le_div_iff₀ hL).mp (Int.floor_le _)
  have hu : z < ((k:ℝ)+1)*L := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one _)
  have hp : 0 < (n:ℝ)*L := by positivity
  have hb := abs_le.mp hz
  have hk : -(n:ℤ) ≤ k := by
    by_contra! h
    have hh : (k:ℝ)+1 ≤ -(n:ℝ) := by exact_mod_cast (show k+1 ≤ -(n:ℤ) by omega)
    linarith only [mul_le_mul_of_nonneg_right hh hL.le,hb.1,hu,hp]
  have hk' : k < (n:ℤ) := by
    by_contra! h
    have hh : (n:ℝ) ≤ k := by exact_mod_cast h
    linarith only [mul_le_mul_of_nonneg_right hh hL.le,hb.2,hl,hp]
  exact ⟨k,mem_Ico.mpr ⟨hk,hk'⟩,mem_Icc.mpr ⟨hk,hk'.le⟩,
    mem_Icc.mpr ⟨by omega,by omega⟩,sub_nonneg.mpr hl,by linarith only [hu]⟩

/-- A point in a half-open period has a containing cell even before
the strict separation of the cuts is used. -/
theorem half_open_cell {c : ℕ → ℝ} {N : ℕ} {z : ℝ} (hl : c 0 ≤ z) (hr : z < c N) :
    ∃ i < N, z ∈ Set.Ico (c i) (c (i+1)) := by
  induction N with
  | zero => exact (hr.not_ge hl).elim
  | succ n ih =>
    rcases lt_or_ge z (c n) with h | h
    · obtain ⟨i,hi,hi'⟩ := ih h
      exact ⟨i,by omega,hi'⟩
    · exact ⟨n,by omega,h,hr⟩

end FormalDerivativeElementary
