import FormalDerivativeRiemann.BinomialKernel

/-!
# 倒数尺度的精确格点误差与尾积分分解
-/

namespace FormalDerivativeRiemann.ClassicalZeta

open Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction
open scoped ArithmeticFunction.vonMangoldt
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {ι : Type*} [Fintype ι] {w : ι → ℂ} {d : ι → ℕ} {a : ℝ}

noncomputable def recipScale (d : ι → ℕ) (i : ι) : ℝ := (d i : ℝ)⁻¹

theorem recipScale_bounds (hd : ∀ i, 0 < d i) (i : ι) :
    0 < recipScale d i ∧ recipScale d i ≤ 1 := by
  have hi : (1 : ℝ) ≤ d i := by exact_mod_cast hd i
  exact ⟨inv_pos.mpr (zero_lt_one.trans_le hi), inv_le_one_of_one_le₀ hi⟩

noncomputable def gridValue (w : ι → ℂ) (d : ι → ℕ) (n : ℕ) : ℂ :=
  ∑ i, w i * ((n / d i : ℕ) : ℂ)

theorem floorBlend_grid (w : ι → ℂ) (d : ι → ℕ) (x : ℝ) :
    floorBlend w (recipScale d) x = gridValue w d ⌊x⌋₊ := by
  simp only [floorBlend, recipScale, floorCount, ← div_eq_inv_mul, Nat.floor_div_natCast, gridValue]

noncomputable def gridPrefix (a : ℝ) (w : ι → ℂ) (d : ι → ℕ) (N : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 N, (((n : ℝ)^(-a) - ((n : ℝ)+1)^(-a))/a) * ‖1 - gridValue w d n‖

noncomputable def gridTail (a : ℝ) (w : ι → ℂ) (d : ι → ℕ) (N : ℕ) : ℝ :=
  ∫ t in Set.Ioi ((N : ℝ)+1), t^(-a-1) * ‖1 - floorBlend w (recipScale d) t‖

theorem split_grid_integral {f : ℝ → ℝ} {x : ℝ}
    (hi : IntegrableOn f (Set.Ioi x) volume) :
    (∫ t in Set.Ioi x, f t) =
      (∫ t in Set.Ico x (x+1), f t) + ∫ t in Set.Ioi (x+1), f t := by
  have hx : x ≤ x + 1 := by linarith
  rw [integral_Ico_eq_integral_Ioc, ← setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl)
    measurableSet_Ioi (hi.mono_set Set.Ioc_subset_Ioi_self)
      (hi.mono_set (Set.Ioi_subset_Ioi hx)), Set.Ioc_union_Ioi_eq_Ioi hx]

theorem grid_power_mass (ha : 0 < a) {x : ℝ} (hx : 0 < x) :
    (∫ t in Set.Ico x (x+1), t^(-a-1)) = (x^(-a) - (x+1)^(-a))/a := by
  have hl : -a-1 < -1 := by linarith
  have h := split_grid_integral (integrableOn_Ioi_rpow_of_lt hl hx)
  rw [integral_Ioi_rpow_of_lt hl hx, integral_Ioi_rpow_of_lt hl (by linarith : 0 < x+1),
    sub_add_cancel] at h
  rw [eq_sub_of_add_eq h.symm]
  ring

theorem gridTail_step
    (hd : ∀ i, 0 < d i) (hb : ∑ i, w i * (recipScale d i : ℂ) = 0) (ha : 0 < a) (N : ℕ) :
    gridTail a w d N =
      ((((N : ℝ)+1)^(-a) - ((N : ℝ)+1+1)^(-a))/a) * ‖1 - gridValue w d (N+1)‖ +
      gridTail a w d (N+1) := by
  have hi := (blendError_integrable (recipScale_bounds hd) hb ha).mono_set
    (Set.Ioi_subset_Ioi (show (1 : ℝ) ≤ N+1 by simp))
  unfold gridTail
  rw [split_grid_integral hi, Nat.cast_add, Nat.cast_one, ← grid_power_mass ha (by positivity :
    (0 : ℝ) < N+1), ← integral_mul_const]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ico fun t ht => ?_
  have ht0 : 0 ≤ t := le_trans (by positivity) ht.1
  have hf : ⌊t⌋₊ = N+1 := (Nat.floor_eq_iff ht0).mpr (by simpa using ht)
  rw [floorBlend_grid, hf]

theorem blendError_eq_prefix_add_tail
    (hd : ∀ i, 0 < d i) (hb : ∑ i, w i * (recipScale d i : ℂ) = 0) (ha : 0 < a) (N : ℕ) :
    blendError a w (recipScale d) = gridPrefix a w d N + gridTail a w d N := by
  induction N with
  | zero => simp [gridPrefix, gridTail, blendError]
  | succ N ih =>
    rw [ih, gridTail_step hd hb ha N, ← add_assoc]
    unfold gridPrefix
    rw [sum_Icc_succ_top (by omega : 1 ≤ N+1), Nat.cast_add, Nat.cast_one]

end FormalDerivativeRiemann.ClassicalZeta
