module

public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

public section

namespace FormalDerivativeElementary
open Filter
set_option autoImplicit false

/-- A rational prime in a unit logarithmic interval, including at small scales. -/
theorem prime_in_log_unit {X : ℝ} (hx : 0 ≤ X) :
    ∃ p : ℕ, p.Prime ∧ X < Real.log p ∧ Real.log p ≤ X+1 := by
  let n := ⌊Real.exp X⌋₊
  have hn : 1 ≤ n := (Nat.one_le_floor_iff _).mpr (Real.one_le_exp_iff.mpr hx)
  obtain ⟨p,hp,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul n (Nat.ne_of_gt hn)
  have hpos : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  refine ⟨p,hp,(Real.lt_log_iff_exp_lt hpos).mpr ?_,(Real.log_le_iff_le_exp hpos).mpr ?_⟩
  · exact (Nat.lt_floor_add_one (Real.exp X)).trans_le
      (show (n:ℝ) + 1 ≤ p by exact_mod_cast hl)
  · rw [Real.exp_add]
    have h₁ : (p:ℝ) ≤ 2*(n:ℝ) := by exact_mod_cast hu
    have h₂ : (n:ℝ) ≤ Real.exp X := Nat.floor_le (Real.exp_pos X).le
    have h₃ : 2 ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
    exact h₁.trans ((mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 2)).trans
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left h₃ (Real.exp_pos X).le))

/-- Add two prime endpoints around a narrower band. The left endpoint
is displaced by the fixed width b of the moving window. -/
theorem prime_log_bracket {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ T : ℝ in atTop, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      T-δ*T ≤ Real.log p ∧ Real.log p + b ≤ T-d*T ∧
      T+d*T ≤ Real.log q ∧ Real.log q ≤ T+δ*T := by
  let d := min (δ/2) (1/4)
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  refine ⟨d,hd,?_⟩
  filter_upwards [eventually_ge_atTop ((1+b)/d),eventually_ge_atTop 0] with T hT ht
  have h₁ := (div_le_iff₀ hd).mp hT
  have h₂ := mul_le_mul_of_nonneg_right (show d ≤ δ/2 from min_le_left _ _) ht
  have h₃ := mul_le_mul_of_nonneg_right (show d ≤ 1/4 from min_le_right _ _) ht
  obtain ⟨p,hp,hpl,hpu⟩ := prime_in_log_unit (X := T-2*(d*T)) (by linarith)
  obtain ⟨q,hq,hql,hqu⟩ := prime_in_log_unit (X := T+d*T) (by positivity)
  exact ⟨p,q,hp,hq,by linarith,by linarith,hql.le,by linarith⟩

end FormalDerivativeElementary
