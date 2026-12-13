import FormalDerivativeRiemann.DedekindHeightValuation

/-!
# 同时适用于数域与有理数域的增长高度
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Polynomial Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

noncomputable def jointWidth (T : ℝ) : ℝ := min (boxWidth K T) (boxWidth ℚ T)

theorem jointWidth_pos (T : ℝ) : 0 < jointWidth K T :=
  lt_min (boxWidth_pos K T) (boxWidth_pos ℚ T)

noncomputable def allowedHeights (c : ℕ) : Finset ℕ := by
  classical
  exact (range (c+1)).filter fun t : ℕ => (t:ℝ)^2 ≤ 2*c*jointWidth K t

theorem mem_allowedHeights {c t : ℕ} :
    t ∈ allowedHeights K c ↔ t ≤ c ∧ (t:ℝ)^2 ≤ 2*c*jointWidth K t := by
  simp only [allowedHeights,mem_filter,mem_range,Nat.lt_succ_iff]

theorem allowedHeights_nonempty (c : ℕ) : (allowedHeights K c).Nonempty := by
  have hp := jointWidth_pos K 0
  refine ⟨0,(mem_allowedHeights K).mpr ⟨Nat.zero_le _,?_⟩⟩
  rw [Nat.cast_zero,zero_pow (by decide : 2 ≠ 0)]
  positivity

noncomputable def movingHeight (c : ℕ) : ℕ :=
  (allowedHeights K c).max' (allowedHeights_nonempty K c)

theorem movingHeight_spec (c : ℕ) :
    (movingHeight K c:ℝ)^2 ≤ 2*c*jointWidth K (movingHeight K c) :=
  ((mem_allowedHeights K).mp (max'_mem _ (allowedHeights_nonempty K c))).2

theorem movingHeight_mono : Monotone (movingHeight K) := by
  intro a b hab
  refine le_max' _ _ ((mem_allowedHeights K).mpr ⟨?_,?_⟩)
  · exact ((mem_allowedHeights K).mp (max'_mem _ (allowedHeights_nonempty K a))).1.trans hab
  · refine (movingHeight_spec K a).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr hab) (by norm_num)) (jointWidth_pos K _).le

theorem movingHeight_tendsto : Tendsto (movingHeight K) atTop atTop := by
  refine tendsto_atTop.2 fun t => ?_
  have hp := jointWidth_pos K t
  filter_upwards [eventually_ge_atTop t,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((t:ℝ)^2 / (2*jointWidth K t)))] with c hc hh
  refine le_max' _ _ ((mem_allowedHeights K).mpr ⟨hc,?_⟩)
  rw [mul_comm (2:ℝ) (c:ℝ),mul_assoc]
  exact (div_le_iff₀ (by positivity)).mp hh

end FormalDerivativeRiemann.Dedekind
