import FormalDerivativeCollatz.CoupledHeightRecord

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- Total excess above the last height, with multiplicity. -/
def heightOverhang (h : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, max (h i - h n) 0

noncomputable def heightMean (h : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ i ∈ range n, h i) / ((n : ℝ)*(n+1))

theorem height_balance_split (h : ℕ → ℝ) (n : ℕ) :
    heightBalance h n = (n : ℝ)*h n - 2*(∑ i ∈ range n, h i) + 2*heightOverhang h n := by
  have he : (∑ i ∈ range n, min (h i) (h n)) =
      (∑ i ∈ range n, h i) - heightOverhang h n := by
    unfold heightOverhang
    rw [← sum_sub_distrib]
    refine sum_congr rfl ?_
    intro i _
    rcases le_total (h i) (h n) with hi|hi
    · rw [min_eq_left hi, max_eq_right (sub_nonpos.mpr hi), sub_zero]
    rw [min_eq_right hi, max_eq_left (sub_nonneg.mpr hi)]
    ring
  rw [heightBalance,he]
  ring

/-- The sum of all capped excesses is bounded using the worst drop. -/
theorem height_overhang_cap {h : ℕ → ℝ} {n : ℕ} {d : ℝ} (hd : 0 ≤ d)
    (hm : ∀ i < n, h i - h n ≤ d) :
    0 ≤ heightOverhang h n ∧ heightOverhang h n ≤ (n : ℝ)*d := by
  unfold heightOverhang
  refine ⟨sum_nonneg (fun i _ => le_max_right _ _), ?_⟩
  calc
    _ ≤ ∑ _i ∈ range n, d := sum_le_sum fun i hi => max_le (hm i (mem_range.mp hi)) hd
    _ = _ := by simp

/-- The cap correction has one sign in the normalized recurrence. -/
theorem height_mean_increment (h : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    heightMean h (n+1) - heightMean h n =
      (heightBalance h n - 2*heightOverhang h n) / ((n : ℝ)*(n+1)*(n+2)) := by
  rw [height_balance_split,add_sub_cancel_right,heightMean,heightMean,sum_range_succ]
  push_cast
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [show (n : ℝ)+1+1 = n+2 by ring]
  field_simp
  ring

end FormalDerivativeCollatz.Coupling
