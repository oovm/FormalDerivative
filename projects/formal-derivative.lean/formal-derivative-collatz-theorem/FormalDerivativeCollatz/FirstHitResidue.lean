import FormalDerivativeCollatz.PrefixMass

/-! At each shortcut tick there is exactly one division by two.
Only an odd input contributes a factor to the normalized height. -/

namespace FormalDerivativeCollatz

open Finset Function
set_option autoImplicit false
set_option maxHeartbeats 700000

noncomputable def tickError (y : ℕ) : ℝ := (y % 2 : ℕ) / (3 * (y : ℝ))

theorem tickError_bounds (y : ℕ) : 0 ≤ tickError y ∧ tickError y ≤ (y : ℝ)⁻¹ / 3 := by
  unfold tickError
  refine ⟨by positivity,?_⟩
  have h : ((y % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (show y % 2 ≤ 1 by omega)
  calc
    _ ≤ 1 / (3 * (y : ℝ)) := div_le_div_of_nonneg_right h (by positivity)
    _ = _ := by rw [one_div,mul_inv,div_eq_mul_inv,mul_comm]

theorem shortcut_pos_iterate {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < shortcut^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih => rw [iterate_succ_apply']; exact shortcut_pos ih

private theorem tick_factor {y : ℕ} (hy : 0 < y) :
    2 * (shortcut y : ℝ) = 3 ^ (y % 2) * (y : ℝ) * (1 + tickError y) := by
  have he : 2 * (shortcut y : ℝ) = 3 ^ (y % 2) * (y : ℝ) + (y % 2 : ℕ) := by
    exact_mod_cast twice_shortcut y
  have hyp : 0 < (y : ℝ) := by exact_mod_cast hy
  rw [he]
  unfold tickError
  rcases Nat.mod_two_eq_zero_or_one y with h|h
  · simp [h]
  · rw [h,pow_one,Nat.cast_one]
    field_simp

theorem shortcut_residue_product {n : ℕ} (hn : 0 < n) (k : ℕ) :
    2 ^ k * (shortcut^[k] n : ℝ) / ((n : ℝ) * 3 ^ oddSteps k n) =
      ∏ j ∈ range k, (1 + tickError (shortcut^[j] n)) := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  induction k with
  | zero => simp [oddSteps,hp.ne']
  | succ k ih =>
    rw [prod_range_succ,← ih,pow_succ,iterate_succ_apply',mul_assoc,
      tick_factor (shortcut_pos_iterate hn k),oddSteps_succ,pow_add]
    field_simp

private theorem tick_product_bound (n k : ℕ) :
    (∏ j ∈ range k, (1 + tickError (shortcut^[j] n))) ∈
      Set.Icc (1 : ℝ) (Real.exp ((∑ j ∈ range k, (shortcut^[j] n : ℝ)⁻¹) / 3)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ,sum_range_succ,add_div,Real.exp_add]
    have ht := tickError_bounds (shortcut^[k] n)
    have hlo : 1 ≤ 1 + tickError (shortcut^[k] n) := le_add_of_nonneg_right ht.1
    refine ⟨one_le_mul_of_one_le_of_one_le ih.1 hlo,?_⟩
    apply mul_le_mul ih.2 _ (zero_le_one.trans hlo) (Real.exp_pos _).le
    rw [add_comm]
    exact (add_le_add_left ht.2 _).trans (Real.add_one_le_exp _)

theorem prefix_residue_bound {n k : ℕ} (hn : 0 < n)
    (hi : Set.InjOn (fun j => shortcut^[j] n) (Set.Iio k))
    (p : ℕ) (hl : ∀ j < k, 32 ^ p ≤ shortcut^[j] n) :
    2 ^ k * (shortcut^[k] n : ℝ) / ((n : ℝ) * 3 ^ oddSteps k n) ∈
      Set.Icc (1 : ℝ) (Real.exp (3136 * (31/32 : ℝ) ^ p / 3)) := by
  rw [shortcut_residue_product hn]
  have hb := prefix_reciprocal_tail hi (range k) (by exact Subset.rfl) p
    (fun j hj => hl j (mem_range.mp hj))
  have ht := tick_product_bound n k
  exact ⟨ht.1,ht.2.trans (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hb (by norm_num)))⟩

theorem shortcut_first_hit_inj {n k : ℕ} (he : shortcut^[k] n = 1)
    (hf : ∀ j < k, shortcut^[j] n ≠ 1) :
    Set.InjOn (fun j => shortcut^[j] n) (Set.Iio k) := by
  have hne : ∀ i j : ℕ, i < j → j < k → shortcut^[i] n ≠ shortcut^[j] n := by
    intro i j hij hj eq
    apply hf (k-j+i) (by omega)
    rw [iterate_add_apply,eq,← iterate_add_apply,Nat.sub_add_cancel hj.le,he]
  intro i hi j hj h
  exact le_antisymm (le_of_not_gt fun e => hne j i e hi h.symm)
    (le_of_not_gt fun e => hne i j e hj h)

theorem first_hit_residue_bound {n k : ℕ} (hn : 0 < n) (he : shortcut^[k] n = 1)
    (hf : ∀ j < k, shortcut^[j] n ≠ 1) :
    2 ^ k / ((n : ℝ) * 3 ^ oddSteps k n) ∈ Set.Icc (1 : ℝ) (Real.exp (3136 / 3)) := by
  have h := prefix_residue_bound hn (shortcut_first_hit_inj he hf) 0
    (fun j _ => by rw [pow_zero]; exact shortcut_pos_iterate hn j)
  simpa only [he,Nat.cast_one,mul_one,pow_zero] using h

end FormalDerivativeCollatz
