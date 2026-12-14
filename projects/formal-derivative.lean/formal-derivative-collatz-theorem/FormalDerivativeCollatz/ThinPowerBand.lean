import FormalDerivativeCollatz.FirstVisitPower

/-! A bounded band obstruction follows the entire original odd block.
An empty obstruction band at cofinally many admissible scales suffices
for the escape part of the integer conjecture. -/

namespace FormalDerivativeCollatz

open Function Finset
set_option autoImplicit false
set_option maxHeartbeats 950000

variable {x a : ℕ → ℕ}

theorem minimum_power_miss_block
    (h : ∀ i, 2^a i*x (i+1) = 3*x i+1) (ho : ∀ i, Odd (x i))
    {q : ℕ} (hq : 150 ≤ q) (hl : 6^q ≤ x 0) (hb : 2*x 0 < 3*6^q)
    (hf : ∀ j, x 0 ≤ ordinary^[j] (x 0)) :
    ∀ i ≤ q, x 0 ≤ x i ∧ x i < 2*9^q ∧ PowerMiss (4/5) (x i) := by
  intro i hi
  have hsize : x i < 2*9^q := by
    have he : 3^q*(2*6^q) = 2^q*(2*9^q) := by
      rw [mul_left_comm,← mul_pow,mul_left_comm (2^q),← mul_pow]
      norm_num
    have hu := (shifted_orbit_envelope x a h ho q i hi).trans
      (Nat.mul_le_mul_left _ (show x 0+1 ≤ 2*6^q by omega))
    exact Nat.le_of_mul_le_mul_left (hu.trans_eq he) (Nat.two_pow_pos q)
  obtain ⟨k,hk⟩ := ordinary_reaches_odd h ho i
  refine ⟨by rw [← hk]; exact hf _,hsize,by have := Nat.odd_iff.mp (ho i); omega,fun j => ?_⟩
  refine (short_visit_power_gap hq hsize).trans_le ?_
  rw [← hk,← iterate_add_apply]
  exact_mod_cast (hl.trans (hf _))

def ClearThinBand (q : ℕ) : Prop :=
  ∀ n : ℕ, 6^q ≤ n → n < 2*9^q → ThinSection DyadicSection n →
    ∃ j : ℕ, (ordinary^[j] n:ℝ) ≤ (n:ℝ)^((4:ℝ)/5)

def CofinalClearThinBands : Prop :=
  ∀ B : ℕ, ∃ q > B, RotationDenominator q ∧ ClearThinBand q

theorem no_escape_of_clear_thin_bands (hc : CofinalClearThinBands) :
    NoSummableEscape := by
  intro x a h ho hs
  obtain ⟨q,hq,hr,hc'⟩ := hc (max 150 (x 0))
  have hi := (injective_iff_inverse_slope_summable h ho).mpr hs
  have hx : x 0 < 6^q := (show x 0 < q by omega).trans (Nat.lt_pow_self (by decide))
  obtain ⟨t,hl,_,_,i,_,_,hd,hu,_,hf,hm⟩ :=
    escape_forces_thin_power_miss h ho hi hr (by omega) hx
  have hn : 6^q ≤ x (t+i) := hl.trans (hf 0)
  obtain ⟨j,hj⟩ := hc' _ hn hu hd
  exact (hm.2 j).not_ge hj

theorem collatz_iff_clear_thin_bands_and_cycles :
    IntegerCollatz ↔ CofinalClearThinBands ∧ OnlyUnitCycle := by
  constructor
  · intro h
    refine ⟨fun B => ?_,(integerCollatz_iff_escape_and_cycles.mp h).2⟩
    obtain ⟨q,hq,hr⟩ := rotation_denominators_unbounded B
    refine ⟨q,hq,hr,fun n hn _ _ => ?_⟩
    have hp : 1 ≤ n := (Nat.one_le_pow q 6 (by decide)).trans hn
    obtain ⟨j,hj⟩ := h n hp
    refine ⟨j,?_⟩
    rw [hj,Nat.cast_one]
    exact Real.one_le_rpow (by exact_mod_cast hp) (by norm_num)
  · rintro ⟨hc,hu⟩
    exact integerCollatz_iff_escape_and_cycles.mpr ⟨no_escape_of_clear_thin_bands hc,hu⟩

end FormalDerivativeCollatz
