module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

public section

/-! A uniform scalar allowance for sampling, endpoint loss and exponential discounting. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The cost of attenuating the target and discarding the two errors
fits in three quarters of the original excess. -/
theorem power_score_budget {m B L n a : ℝ} (hb : 32 ≤ B) (hm : B ≤ m)
    (hl : 0 ≤ L) (hL : L ≤ B) (hn : n ≤ B) (ha : a ≤ B) :
    m*B * (1/(m^2*B^4)) ≤ 1 ∧
    a+B/m+B/(4*m) ≤ (1-m*B*(1/(m^2*B^4))) *
      (a+2*(B/m) - (m^3*(1/(m^2*B^4))*(2*(L/m^4)) + (2*n+1)*(1/(m^2*B^4)))) := by
  have bp : 0 < B := by linarith
  have mp : 0 < m := by linarith
  have h1 : 1 ≤ m := by linarith
  have hb3 : 32 ≤ B^3 := by
    have hpow := pow_le_pow_right₀ (by linarith : 1 ≤ B) (by decide : 1 ≤ (3:ℕ))
    exact hb.trans (by simpa using hpow)
  let u := B/m
  let r := m*B*(1/(m^2*B^4))
  let D := 1/(m^2*B^4)
  have hu : 0 ≤ u := by unfold u; positivity
  have hu' : u ≤ 1 := (div_le_one mp).mpr hm
  have hr : 0 ≤ r := by unfold r; positivity
  have hrB : r*B ≤ u/32 := by
    unfold r u
    field_simp
    linarith only [hb3]
  have hr' : r ≤ 1 := by
    linarith only [hrB,hu',mul_le_mul_of_nonneg_left hb hr,hr]
  have hD : D ≤ r := by
    have hmb : 1 ≤ m*B := one_le_mul_of_one_le_of_one_le h1 (by linarith)
    exact le_mul_of_one_le_left (by unfold D; positivity) hmb
  have hgrid : m^3*D*(2*(L/m^4)) ≤ 2*B*r := by
    have he : m^3*D*(2*(L/m^4)) = (2*L/m)*D := by field_simp
    rw [he]
    apply (mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ 2*L/m)).trans
    exact mul_le_mul_of_nonneg_right ((div_le_self (by positivity) h1).trans
      (by linarith only [hL])) hr
  have hedge : (2*n+1)*D ≤ 3*B*r := by
    have hd : 0 ≤ D := by unfold D; positivity
    exact (mul_le_mul_of_nonneg_right (by linarith only [hb,hn] : 2*n+1 ≤ 3*B) hd).trans
      (mul_le_mul_of_nonneg_left hD (by positivity))
  have hh : a + 2*u ≤ 3*B := by linarith only [ha,hb,hu']
  have loss := mul_le_mul_of_nonneg_left (add_le_add hgrid hedge) (sub_nonneg.mpr hr')
  refine ⟨hr',?_⟩
  rw [show B/(4*m) = u/4 by unfold u; ring]
  change a+u+u/4 ≤ (1-r)*(a+2*u-(m^3*D*(2*(L/m^4))+(2*n+1)*D))
  linarith only [loss,hrB,hu,mul_le_mul_of_nonneg_left hh hr,
    mul_nonneg bp.le (sq_nonneg r)]

end FormalDerivativeElementary
