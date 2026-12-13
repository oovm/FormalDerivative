module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Real.Basic
import Mathlib.Tactic

public section

/-! Separate the exact diagonal before measuring correlations within a partition. -/
namespace FormalDerivativeElementary
open Finset
open scoped Classical
set_option autoImplicit false

variable {ι κ : Type*}

/-- Ordered pairs of distinct indices; a pair in different fibers contributes zero. -/
@[expose] noncomputable def withinFiberPairs (s : Finset ι) (f : ι → ℝ) (c : ι → κ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ (s.filter fun j => c j = c i).erase i, f i * f j

theorem withinFiberPairs_add_diag (s : Finset ι) (f : ι → ℝ) (c : ι → κ) :
    withinFiberPairs s f c + ∑ i ∈ s, (f i)^2 =
      ∑ a ∈ s.image c, (∑ i ∈ s.filter (fun i => c i = a), f i)^2 := by
  let u := fun a => s.filter (fun i => c i = a)
  let F := fun i => f i * (∑ j ∈ u (c i), f j)
  have hmap : ∀ i ∈ s, c i ∈ s.image c := fun _ hi => mem_image_of_mem c hi
  calc
    _ = ∑ i ∈ s, F i := by
      rw [withinFiberPairs, ← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      unfold F
      rw [mul_sum, sq]
      exact sum_erase_add _ (fun j => f i * f j) (mem_filter.mpr ⟨hi,rfl⟩)
    _ = _ := by
      rw [← sum_fiberwise_of_maps_to (g := c) hmap]
      refine sum_congr rfl fun a _ => ?_
      rw [sq, sum_mul]
      refine sum_congr rfl fun i hi => ?_
      unfold F
      rw [(mem_filter.mp hi).2]

/-- The number of occupied fibers is the only partition loss. -/
theorem sum_sq_le_fiber_pairs (s : Finset ι) (f : ι → ℝ) (c : ι → κ) :
    (∑ i ∈ s, f i)^2 ≤ (s.image c).card *
      (withinFiberPairs s f c + ∑ i ∈ s, (f i)^2) := by
  rw [withinFiberPairs_add_diag]
  have h := sum_mul_sq_le_sq_mul_sq (s.image c) (fun _ => (1:ℝ))
    (fun a => ∑ i ∈ s.filter (fun i => c i = a), f i)
  have hmap : ∀ i ∈ s, c i ∈ s.image c := fun _ hi => mem_image_of_mem c hi
  simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,
    sum_fiberwise_of_maps_to (g := c) hmap] using h

end FormalDerivativeElementary
