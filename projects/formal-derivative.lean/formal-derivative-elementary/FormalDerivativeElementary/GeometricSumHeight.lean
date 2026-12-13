module

public import Mathlib.NumberTheory.Height.Basic
import Mathlib.Tactic

public section

/-! The powers in a geometric sum share the same local height budget. -/
namespace FormalDerivativeElementary
open Height AdmissibleAbsValues Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K : Type*} [Field K] [AdmissibleAbsValues K]

theorem geom_local_term (v : AbsoluteValue K ℝ) (x : K) {i n : ℕ} (hi : i < n) :
    v (x^i) ≤ max (v (x^(n-1))) 1 := by
  rw [map_pow,map_pow]
  rcases le_total (v x) 1 with h|h
  · exact (pow_le_one₀ (v.nonneg x) h).trans (le_max_right _ _)
  · exact (pow_le_pow_right₀ h (show i ≤ n-1 by omega)).trans (le_max_left _ _)

theorem geom_mulHeight (x : K) {n : ℕ} (hn : 0 < n) :
    mulHeight₁ (∑ i ∈ range n, x^i) ≤ (n:ℝ)^totalWeight K * mulHeight₁ (x^(n-1)) := by
  have hs : (range n).Nonempty := nonempty_range_iff.mpr hn.ne'
  have ha (v : AbsoluteValue K ℝ) :
      max (v (∑ i ∈ range n, x^i)) 1 ≤ (n:ℝ) * max (v (x^(n-1))) 1 := by
    refine max_le ?_ (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn) (le_max_right _ _))
    refine (v.sum_le (range n) (fun i => x^i)).trans ?_
    calc
      _ ≤ ∑ _i ∈ range n, max (v (x^(n-1))) 1 :=
        sum_le_sum fun i hi => geom_local_term v x (mem_range.mp hi)
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]
  have hf (v : nonarchAbsVal (K := K)) :
      max (v.val (∑ i ∈ range n, x^i)) 1 ≤ max (v.val (x^(n-1))) 1 := by
    refine max_le ?_ (le_max_right _ _)
    grw [(isNonarchimedean _ v.prop).apply_sum_le_sup hs]
    exact sup'_le hs (fun i => v.val (x^i)) fun i hi => geom_local_term v.val x (mem_range.mp hi)
  have hfin (y : K) :
      Function.HasFiniteMulSupport (fun v : nonarchAbsVal => max (v.val y) 1) := by
    by_cases hy : y = 0
    · simp [hy, Function.HasFiniteMulSupport]
    refine Set.Finite.subset (AdmissibleAbsValues.hasFiniteMulSupport hy) ?_
    intro v hv
    change max (v.val y) 1 ≠ 1 at hv
    change v.val y ≠ 1
    exact fun hu => hv (by rw [hu,max_self])
  simp only [mulHeight₁_eq,totalWeight]
  rw [← mul_assoc,← Multiset.prod_replicate,← Multiset.map_const,← Multiset.prod_map_mul]
  refine mul_le_mul ?_ ?_ (finprod_nonneg fun _ => by positivity)
    (Multiset.prod_map_nonneg fun _ _ => by simp only [Function.const_apply]; positivity)
  · exact Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => by positivity) fun v _ => ha v
  · exact finprod_le_finprod₀ (hfin _) (fun _ => by positivity) (hfin _) hf

theorem geom_logHeight (x : K) {n : ℕ} (hn : 0 < n) :
    logHeight₁ (∑ i ∈ range n, x^i) ≤
      totalWeight K * Real.log n + ((n:ℝ)-1) * logHeight₁ x := by
  have hp := Real.log_le_log (mulHeight₁_pos _) (geom_mulHeight x hn)
  rw [Real.log_mul (by positivity) (mulHeight₁_ne_zero _),Real.log_pow,
    ← logHeight₁_eq_log_mulHeight₁, ← logHeight₁_eq_log_mulHeight₁, logHeight₁_pow,
    Nat.cast_sub hn,Nat.cast_one] at hp
  exact hp

end FormalDerivativeElementary
