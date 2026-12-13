module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

public section

/-! Check clearance, trimming and integer separation for a power mesh. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem power_mesh_fit {m L : ℝ} (hm : 32 ≤ m) (hL : 1/2 ≤ L) (hs : 2*L < m) :
    m^4 * (m^3)^2 * (6*(1/m^20)) ≤ L/m^4/2 ∧
    2*(1/m^20) < L/m^4/2 ∧ m^3 * (2*(L/m^4)) < 1 := by
  have hp : 0 < m := by linarith
  have hpow (j : ℕ) (hj : 1 ≤ j) : 16 ≤ L*m^j := by
    have hh : m ≤ m^j := by
      simpa using pow_le_pow_right₀ (by linarith : 1 ≤ m) hj
    linarith only [hm,hL,hh,mul_le_mul_of_nonneg_right hL (by positivity : 0 ≤ m^j)]
  constructor
  · rw [show m^4 * (m^3)^2 * (6*(1/m^20)) = 6/m^10 by field_simp]
    have h : 6/m^10 ≤ L/m^4/2 := by
      field_simp
      linarith only [hpow 6 (by decide)]
    exact h
  constructor
  · field_simp
    linarith only [hpow 16 (by decide)]
  · field_simp
    linarith only [hs]

end FormalDerivativeElementary
