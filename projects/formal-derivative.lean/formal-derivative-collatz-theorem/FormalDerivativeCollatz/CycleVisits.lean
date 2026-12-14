import FormalDerivativeCollatz.NormalizedHeight
import Mathlib.Dynamics.PeriodicPts.Defs

/-! 环上的时间平移有逆。一个完整的互异周期也能使用几何尾界，
无需把总步数放进分母，也不假设时间平移小于周期。 -/

namespace FormalDerivativeCollatz

open Finset Function
set_option autoImplicit false
set_option maxHeartbeats 700000

theorem separated_of_period {s : Finset ℕ} {P : ℕ} (hp : 0 < P)
    (hs : ∀ n ∈ s, IsPeriodicPt shortcut P n) : ShiftSeparated s := by
  intro k y hy z hz he
  have hle : k ≤ P*k := Nat.le_mul_of_pos_left k hp
  have eq := congrArg (shortcut^[P*k-k]) he
  change shortcut^[P*k-k] (shortcut^[k] y) = shortcut^[P*k-k] (shortcut^[k] z) at eq
  rwa [← iterate_add_apply,← iterate_add_apply,Nat.sub_add_cancel hle,
    ((hs y hy).mul_const k).eq,((hs z hz).mul_const k).eq] at eq

theorem odd_cycle_reciprocal_bound {x a : ℕ → ℕ}
    (h : ∀ i, 2 ^ a i * x (i+1) = 3*x i+1)
    (ho : ∀ i, Odd (x i)) {r : ℕ} (hr : 0 < r) (hc : x r = x 0)
    (hi : Set.InjOn x ↑(range r)) (p : ℕ) (hl : ∀ i < r, 32 ^ p ≤ x i) :
    ∑ i ∈ range r, (x i : ℝ)⁻¹ ≤ 2976 * (31 / 32 : ℝ) ^ p := by
  let P := ∑ i ∈ range r, a i
  have hp : 0 < P := sum_pos (fun i _ => (shortcut_odd_run (ho i) (h i) (ho _)).1)
    (nonempty_range_iff.mpr hr.ne')
  have hP : IsPeriodicPt shortcut P (x 0) := (odd_clock_realization h ho r).trans hc
  have hs : ShiftSeparated ((range r).image x) := by
    apply separated_of_period hp
    intro n hn
    obtain ⟨i,_,rfl⟩ := mem_image.mp hn
    rw [← odd_clock_realization h ho i]
    exact hP.apply_iterate _
  have hb := separated_reciprocal_bound hs p (by
    intro n hn
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hn
    exact hl i (mem_range.mp hi'))
  rwa [sum_image hi] at hb

end FormalDerivativeCollatz
