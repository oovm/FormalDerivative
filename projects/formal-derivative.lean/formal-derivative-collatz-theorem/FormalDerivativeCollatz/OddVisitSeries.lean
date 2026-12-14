import FormalDerivativeCollatz.OddClock
import FormalDerivativeCollatz.ReciprocalMass
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! 双向核验时间平移。不同的奇数起点若被同一步数合并，则在细时钟上
已有重复。据此把高度计数接回原来的奇数轨道。 -/

namespace FormalDerivativeCollatz

open Finset Function
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {x a : ℕ → ℕ}

theorem odd_visits_separated (h : ∀ i, 2 ^ a i * x (i+1) = 3*x i+1)
    (ho : ∀ i, Odd (x i)) (hi : Injective x) (s : Finset ℕ) :
    ShiftSeparated (s.image x) := by
  intro k y hy z hz he
  obtain ⟨i,_,rfl⟩ := mem_image.mp hy
  obtain ⟨j,_,rfl⟩ := mem_image.mp hz
  rw [← odd_clock_realization h ho i,← odd_clock_realization h ho j] at he ⊢
  rw [← iterate_add_apply,← iterate_add_apply] at he
  have hh := odd_orbit_forces_injective h ho hi he
  rw [Nat.add_left_cancel hh]

theorem odd_reciprocal_tail (h : ∀ i, 2 ^ a i * x (i+1) = 3*x i+1)
    (ho : ∀ i, Odd (x i)) (hi : Injective x) (s : Finset ℕ) (p : ℕ)
    (hl : ∀ i ∈ s, 32 ^ p ≤ x i) :
    ∑ i ∈ s, (x i : ℝ)⁻¹ ≤ 2976 * (31/32 : ℝ) ^ p := by
  have hb := separated_reciprocal_bound (odd_visits_separated h ho hi s) p (by
    intro n hn
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hn
    exact hl i hi')
  rwa [sum_image hi.injOn] at hb

theorem odd_reciprocal_summable (h : ∀ i, 2 ^ a i * x (i+1) = 3*x i+1)
    (ho : ∀ i, Odd (x i)) (hi : Injective x) :
    Summable (fun i => (x i : ℝ)⁻¹) := by
  refine summable_of_sum_le (c := 2976) (fun i => by positivity) (fun s => ?_)
  simpa only [pow_zero,mul_one] using odd_reciprocal_tail h ho hi s 0
    (fun i _ => by rw [pow_zero]; have := Nat.odd_iff.mp (ho i); omega)

end FormalDerivativeCollatz
