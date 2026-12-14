import FormalDerivativeCollatz.FineSpacing

/-! 两个未合并的细时钟起点。只按窗口中实际出现的错位次数收费。 -/
namespace FormalDerivativeCollatz

open Function Finset
set_option autoImplicit false
set_option maxHeartbeats 700000

def parityDistance (n m r : ℕ) : ℕ :=
  ∑ i ∈ range r, if shortcut^[i] n % 2 = shortcut^[i] m % 2 then 0 else 1

noncomputable def fineBudget (n m i : ℕ) : ℝ :=
  runPotential (max n m) i + Real.log 2

variable {n m : ℕ}

theorem fine_match_budget {i t : ℕ} (hne : shortcut^[i] n ≠ shortcut^[i] m)
    (hw : ∀ k < t, shortcut^[i+k] n % 2 = shortcut^[i+k] m % 2) :
    fineBudget n m (i+t+1) ≤ runRatio * fineBudget n m i := by
  have hr : (2:ℝ)^(i+t) ≤ 3^i * ((↑(max n m):ℝ)+1) := by
    exact_mod_cast fine_match_height hne hw
  have hh := Real.log_le_log (by positivity) hr
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at hh
  have hg := (Real.log_lt_log (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) < 3))
  unfold fineBudget runPotential runRatio
  rw [div_mul_eq_mul_div, le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
  push_cast
  push_cast at hh
  linarith only [mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hg.le)]

theorem parity_distance_budget (hne : ∀ i, shortcut^[i] n ≠ shortcut^[i] m) (r : ℕ) :
    fineBudget n m (r+1) ≤ runRatio ^ (parityDistance n m r + 1) * fineBudget n m 0 := by
  have aux (i t : ℕ) (he : ∀ k < t, shortcut^[i+k] n % 2 = shortcut^[i+k] m % 2) :
      fineBudget n m (i+t+1) ≤
        runRatio ^ (parityDistance n m i + 1) * fineBudget n m 0 := by
    induction i generalizing t with
    | zero => simpa [parityDistance] using fine_match_budget (hne 0) he
    | succ i ih =>
      unfold parityDistance
      rw [sum_range_succ]
      by_cases hp : shortcut^[i] n % 2 = shortcut^[i] m % 2
      · simp only [hp, ↓reduceIte, Nat.add_zero]
        rw [show i.succ+t+1 = i+(t+1)+1 by omega]
        apply ih (t+1)
        rintro (_|k) hk
        · simpa using hp
        · simpa only [show i+k.succ = i.succ+k by omega] using he k (by omega)
      · simp only [hp, ↓reduceIte]
        rw [pow_succ', mul_assoc]
        refine (fine_match_budget (hne i.succ) he).trans ?_
        apply mul_le_mul_of_nonneg_left _ (le_trans zero_le_one runRatio_gt_one.le)
        simpa [parityDistance] using ih 0 (by simp)
  simpa using aux r 0 (by simp)

end FormalDerivativeCollatz
