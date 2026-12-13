module

public import Mathlib.NumberTheory.Height.Basic
import Mathlib.Tactic

public section

/-! Subtractive Euclid separates geometric sums in any real absolute value.
Use the order of the two blocks that avoids division by a small power. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false

variable {K : Type*} [Field K]

private theorem geom_blocks (x : K) (m n : ℕ) :
    (∑ i ∈ range (m+n), x^i) = (∑ i ∈ range m, x^i) + x^m * ∑ i ∈ range n, x^i := by
  rw [sum_range_add,mul_sum]
  simp only [pow_add]

theorem geom_subtractive (v : AbsoluteValue K ℝ) (x : K) (m n : ℕ) :
    v (∑ i ∈ range m, x^i) ≤ v (∑ i ∈ range (m+n), x^i) + v (∑ i ∈ range n, x^i) := by
  let g (k : ℕ) := ∑ i ∈ range k, x^i
  have tri (a b : K) : v (a-b) ≤ v a + v b := by
    rw [sub_eq_add_neg]
    exact (v.add_le _ _).trans (by rw [map_neg_eq_map])
  change v (g m) ≤ v (g (m+n)) + v (g n)
  rcases le_total (v x) 1 with h|h
  · have he : g m = g (m+n) - x^m*g n := by
      unfold g
      rw [geom_blocks,add_sub_cancel_right]
    calc
      v (g m) = v (g (m+n) - x^m*g n) := congrArg v he
      _ ≤ _ := (tri _ _).trans (add_le_add le_rfl (by
        rw [map_mul,map_pow]
        exact mul_le_of_le_one_left (v.nonneg _) (pow_le_one₀ (v.nonneg x) h)))
  · have he : x^n*g m = g (m+n) - g n := by
      unfold g
      rw [Nat.add_comm m n,geom_blocks,add_sub_cancel_left]
    calc
      v (g m) ≤ v (x^n*g m) := by
        rw [map_mul,map_pow]
        exact le_mul_of_one_le_left (v.nonneg _) (one_le_pow₀ h)
      _ ≤ _ := (congrArg v he).trans_le (tri _ _)

theorem geom_coprime_separation (v : AbsoluteValue K ℝ) (x : K) (m n : ℕ)
    (hm0 : 0 < m) (hn0 : 0 < n) (hc : m.Coprime n) :
    1 ≤ (n:ℝ)*v (∑ i ∈ range m, x^i) + (m:ℝ)*v (∑ i ∈ range n, x^i) := by
  by_cases hm : m = 1
  · subst m
    simp only [range_one,sum_singleton,pow_zero,map_one,Nat.cast_one,mul_one,one_mul]
    exact le_add_of_le_of_nonneg (by exact_mod_cast hn0) (v.nonneg _)
  by_cases hn : n = 1
  · subst n
    simp only [range_one,sum_singleton,pow_zero,map_one,Nat.cast_one,mul_one,one_mul]
    exact le_add_of_nonneg_of_le (v.nonneg _) (by exact_mod_cast hm0)
  have hne : m ≠ n := fun h => hm (by simpa [← h,Nat.Coprime] using hc)
  rcases le_total n m with h|h
  · have ih := geom_coprime_separation v x (m-n) n (by omega) hn0 ((Nat.coprime_sub_self_left h).mpr hc)
    have ha := geom_subtractive v x (m-n) n
    rw [Nat.sub_add_cancel h] at ha
    rw [Nat.cast_sub h] at ih
    linarith only [ih,mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  · have ih := geom_coprime_separation v x m (n-m) hm0 (by omega) ((Nat.coprime_sub_self_right h).mpr hc)
    have ha := geom_subtractive v x (n-m) m
    rw [Nat.sub_add_cancel h] at ha
    rw [Nat.cast_sub h] at ih
    linarith only [ih,mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg m : (0:ℝ) ≤ m)]
termination_by m+n
decreasing_by all_goals omega

end FormalDerivativeElementary
