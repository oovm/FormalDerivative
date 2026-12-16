import FormalDerivativeCollatz.CoupledDyadCount

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- Signed sum of distances to the terminal height, relative to zero. -/
def heightBalance (h : ℕ → ℝ) (n : ℕ) : ℝ :=
  (n : ℝ)*h n - 2*∑ i ∈ range n, min (h i) (h n)

/-- Dropping a cutoff from a previous maximum cannot lower a capped
    sample by more than the proportional change of the cutoff. -/
theorem height_cap_scale {y m a : ℝ} (hy : 0 ≤ y) (hm : y ≤ m)
    (ha : 0 ≤ a) (hl : a ≤ m) :
    a*y ≤ m*min y a := by
  rcases le_total y a with hc|hc
  · rw [min_eq_left hc]
    exact mul_le_mul_of_nonneg_right hl hy
  rw [min_eq_right hc,mul_comm m a]
  exact mul_le_mul_of_nonneg_left hm ha

/-- A fall from a record up to the first lower crossing forces
    a one-sided change of the balance. No division by the record. -/
theorem height_balance_fall {h : ℕ → ℝ} {t s : ℕ} (hts : t ≤ s)
    (hp : ∀ i ≤ s, 0 ≤ h i) (hr : ∀ i ≤ s, h i ≤ h t)
    (hf : ∀ i ∈ Ico t s, h s ≤ h i) :
    h t*heightBalance h s + ((s : ℝ)-t)*h s*h t ≤ h s*heightBalance h t := by
  have he : (∑ i ∈ range t, min (h i) (h t)) = ∑ i ∈ range t, h i := by
    refine sum_congr rfl (fun i hi => min_eq_left ?_)
    exact hr i ((mem_range.mp hi).le.trans hts)
  have hc : h s*(∑ i ∈ range t, h i) ≤ h t*∑ i ∈ range t, min (h i) (h s) := by
    rw [mul_sum,mul_sum]
    refine sum_le_sum ?_
    intro i hi
    have hi' := (mem_range.mp hi).le.trans hts
    exact height_cap_scale (hp i hi') (hr i hi') (hp s le_rfl) (hr s le_rfl)
  have hd : (∑ i ∈ Ico t s, min (h i) (h s)) = ((s : ℝ)-t)*h s := by
    calc
      _ = ∑ _i ∈ Ico t s, h s := sum_congr rfl fun i hi => min_eq_right (hf i hi)
      _ = _ := by rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hts]
  unfold heightBalance
  rw [he, ← sum_range_add_sum_Ico _ hts,hd]
  linarith only [hc]

end FormalDerivativeCollatz.Coupling
