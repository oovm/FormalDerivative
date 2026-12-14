import FormalDerivativeCollatz.IntegerCriterion

/-! A contracting prefix need not be used as a certificate of actual descent.
An escaping orbit has arbitrarily late tails whose slopes never contract. -/

namespace FormalDerivativeCollatz

open Finset Function Filter
set_option autoImplicit false
set_option maxHeartbeats 700000

theorem prefixSlope_concat (a : ℕ → ℕ) (i r : ℕ) :
    prefixSlope a (i+r) = prefixSlope a i * prefixSlope (fun j => a (i+j)) r := by
  unfold prefixSlope
  rw [sum_range_add,pow_add,pow_add]
  ring

variable {x a : ℕ → ℕ}

theorem escape_noncontracting_tails (h : ∀ i, 2 ^ a i * x (i+1) = 3*x i+1)
    (ho : ∀ i, Odd (x i)) (hi : Injective x) (B N : ℕ) :
    ∃ i ≥ N, B ≤ x i ∧ ∀ r, 1 ≤ prefixSlope (fun j => a (i+j)) r := by
  have ht := (injective_iff_slope_tendsto h ho).mp hi
  rw [← Nat.cofinite_eq_atTop] at ht
  obtain ⟨m,hm⟩ := eventually_atTop.1 (hi.nat_tendsto_atTop.eventually_ge_atTop B)
  obtain ⟨i,hi',hmin⟩ := ht.exists_within_forall_le (s := Set.Ici (max m N)) Set.nonempty_Ici
  change max m N ≤ i at hi'
  refine ⟨i,by omega,hm i (by omega),fun r => ?_⟩
  have hb := hmin (i+r) (Set.mem_Ici.mpr (by omega))
  rw [prefixSlope_concat] at hb
  exact (le_mul_iff_one_le_right (prefixSlope_pos a i)).mp hb

theorem contracting_prefix_of_no_escape (hne : NoSummableEscape)
    (h : ∀ i, 2 ^ a i * x (i+1) = 3*x i+1) (ho : ∀ i, Odd (x i))
    {ε : ℝ} (he : 0 < ε) : ∃ r, prefixSlope a r < ε := by
  by_contra! hn
  have hns := hne x a h ho
  have hi : ¬ Injective x := fun hi => hns (inverse_slope_summable h ho hi)
  have hf : ¬ Injective (fun k : ℕ => shortcut^[k] (x 0)) := by
    intro hf
    apply hi
    have ht : StrictMono (fun r : ℕ => ∑ j ∈ range r, a j) := by
      refine strictMono_nat_of_lt_succ fun r => ?_
      rw [sum_range_succ]
      exact Nat.lt_add_of_pos_right (shortcut_odd_run (ho r) (h r) (ho _)).1
    intro u v heq
    rw [← odd_clock_realization h ho u,← odd_clock_realization h ho v] at heq
    exact ht.injective (hf heq)
  obtain ⟨B,hB⟩ := shortcut_repeat_bounded hf
  apply hns
  apply summable_of_sum_range_le (c := 3 * ((B : ℝ) / ε))
    (fun r => (inv_pos.mpr (prefixSlope_pos _ _)).le)
  intro r
  have hx : x r ≤ B := by rw [← odd_clock_realization h ho r]; exact hB _
  have hb : (x r : ℝ) / prefixSlope a r ≤ (B : ℝ) / ε :=
    div_le_div₀ (by positivity) (by exact_mod_cast hx) he (hn r)
  rw [normalized_prefix h] at hb
  linarith [Nat.cast_nonneg (α := ℝ) (x 0)]

def EventualSlopeGlide : Prop :=
  ∃ B : ℕ, ∀ x a : ℕ → ℕ, (∀ i, 2 ^ a i * x (i+1) = 3*x i+1) →
    (∀ i, Odd (x i)) → B ≤ x 0 → ∃ r, prefixSlope a r < 1

theorem no_escape_iff_eventual_slope_glide :
    NoSummableEscape ↔ EventualSlopeGlide := by
  constructor
  · intro hne
    exact ⟨0,fun _ _ h ho _ => contracting_prefix_of_no_escape hne h ho zero_lt_one⟩
  · rintro ⟨B,hB⟩ x a h ho hs
    have hi := (injective_iff_inverse_slope_summable h ho).mpr hs
    obtain ⟨i,_,hxi,hmin⟩ := escape_noncontracting_tails h ho hi B 0
    obtain ⟨r,hr⟩ := hB (fun j => x (i+j)) (fun j => a (i+j))
      (fun j => by rw [← add_assoc]; exact h _) (fun _ => ho _) hxi
    exact (hmin r).not_gt hr

theorem integerCollatz_iff_slope_glide_and_cycles :
    IntegerCollatz ↔ EventualSlopeGlide ∧ OnlyUnitCycle := by
  rw [integerCollatz_iff_escape_and_cycles,no_escape_iff_eventual_slope_glide]

end FormalDerivativeCollatz
