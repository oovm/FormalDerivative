import FormalDerivativeCollatz.WindowSlope

/-! One fixed integer must pass every available past test and every
sufficiently long future test. The future threshold is shared by all pasts. -/

namespace FormalDerivativeCollatz

open Finset Function Filter
set_option autoImplicit false
set_option maxHeartbeats 900000

theorem escape_window_tail {x a : ℕ → ℕ}
    (h : ∀ i, 2^a i*x (i+1) = 3*x i+1) (ho : ∀ i, Odd (x i))
    (hi : Injective x) (N : ℕ) :
    ∃ i ≥ N, ∃ Q : ℕ, ∀ q ≥ Q, ∀ p ≤ i, WindowPass p q (x (25*i)) := by
  have ht := (injective_iff_slope_tendsto h ho).mp hi
  let f := fun j : ℕ => prefixSlope a (25*j)
  obtain ⟨k,hk,hmax⟩ := exists_max_image (range (N+1)) f (nonempty_range_iff.mpr (by omega))
  obtain ⟨M,hM⟩ := eventually_atTop.1 (ht.eventually (eventually_gt_atTop (f k)))
  let t := M+N
  obtain ⟨i,hi',hr⟩ := exists_max_image (range (t+1)) f (nonempty_range_iff.mpr (by omega))
  have hn : N ≤ i := by
    by_contra! hlt
    have hl := hmax i (mem_range.mpr (by omega))
    have hu := hr t (mem_range.mpr (by omega))
    have hx : f k < f t := hM (25*t) (by unfold t; omega)
    exact hx.not_ge (hu.trans hl)
  obtain ⟨Q,hQ⟩ := eventually_atTop.1 (ht.eventually_ge_atTop (f i))
  refine ⟨i,hn,Q,fun q hq p hp => ?_⟩
  have hl : prefixSlope a (25*(i-p)) ≤ prefixSlope a (25*i) := by
    apply hr
    have := mem_range.mp hi'
    exact mem_range.mpr (by omega)
  have hu : prefixSlope a (25*i) ≤ prefixSlope a (25*i+25*q) := hQ _ (by omega)
  have he : 25*(i-p)+25*p = 25*i := by omega
  have hh := window_of_slope_steps h ho (m := 25*(i-p)) (p := p) (q := q)
    (by rw [he]; exact hl) (by rw [he]; exact hu)
  rwa [he] at hh

end FormalDerivativeCollatz
