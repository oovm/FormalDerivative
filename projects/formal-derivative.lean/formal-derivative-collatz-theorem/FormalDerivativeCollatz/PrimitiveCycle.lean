import FormalDerivativeCollatz.PeriodicMass
import FormalDerivativeCollatz.CycleMismatch

/-! 一个周期只使用从起点到首次返回之前的互异奇数。后续总量估计
对不同周期使用不交支撑，因而不重复计算循环移位。 -/

namespace FormalDerivativeCollatz

open Finset Function
set_option autoImplicit false
set_option maxHeartbeats 700000

structure PrimitiveCycle where
  x : ℕ → ℕ
  a : ℕ → ℕ
  r : ℕ
  step : ∀ i, 2 ^ a i * x (i+1) = 3*x i+1
  odd : ∀ i, Odd (x i)
  pos : 0 < r
  back : x r = x 0
  distinct : Set.InjOn x ↑(range r)

namespace PrimitiveCycle

def support (c : PrimitiveCycle) : Finset ℕ := (range c.r).image c.x

noncomputable def gap (c : PrimitiveCycle) : ℝ :=
  (∑ i ∈ range c.r, c.a i : ℕ) * Real.log 2 - c.r * Real.log 3

theorem returns (c : PrimitiveCycle) {n : ℕ} (hn : n ∈ c.support) : Returns n := by
  let P := ∑ i ∈ range c.r, c.a i
  have hp : 0 < P := sum_pos (fun i _ =>
    (shortcut_odd_run (c.odd i) (c.step i) (c.odd _)).1) (nonempty_range_iff.mpr c.pos.ne')
  have hP : IsPeriodicPt shortcut P (c.x 0) :=
    (odd_clock_realization c.step c.odd c.r).trans c.back
  obtain ⟨i,_,rfl⟩ := mem_image.mp hn
  rw [← odd_clock_realization c.step c.odd i]
  exact ⟨P,hp,hP.apply_iterate _⟩

theorem gap_pos (c : PrimitiveCycle) : 0 < c.gap :=
  (odd_cycle_log_gap c.step c.odd c.pos c.back c.distinct 0 (fun i _ => by
    rw [pow_zero]
    have := Nat.odd_iff.mp (c.odd i)
    omega)).1

theorem gap_le_mass (c : PrimitiveCycle) :
    c.gap ≤ (∑ n ∈ c.support, (n : ℝ)⁻¹) / 3 := by
  have hu := normalized_upper c.step c.odd c.r
  rw [c.back,div_eq_mul_inv] at hu
  have hx : 0 < (c.x 0 : ℝ) := by
    have := Nat.odd_iff.mp (c.odd 0)
    exact_mod_cast (show 0 < c.x 0 by omega)
  have hh := Real.log_le_log (inv_pos.mpr (prefixSlope_pos c.a c.r))
    (le_of_mul_le_mul_left hu hx)
  rw [prefixSlope,inv_div,Real.log_div (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_exp] at hh
  rw [support,sum_image c.distinct]
  exact hh

end PrimitiveCycle

end FormalDerivativeCollatz
