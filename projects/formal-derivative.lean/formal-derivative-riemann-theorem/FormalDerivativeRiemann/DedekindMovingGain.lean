import FormalDerivativeRiemann.DedekindMovingHeight

/-!
# 增量的分子随中心趋于无穷；同时保留两个域共用的带宽条件
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Polynomial Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

noncomputable def movingGain (c : ℕ) : ℝ := (movingHeight K c:ℝ)^2 / (8*c)

theorem movingGain_spec {c : ℕ} (hc : 0 < c) :
    4*movingGain K c ≤ jointWidth K (movingHeight K c) ∧
      2*(c:ℝ)*(4*movingGain K c) = (movingHeight K c:ℝ)^2 := by
  have ht : (0:ℝ) < c := by exact_mod_cast hc
  have he : 2*(c:ℝ)*(4*movingGain K c) = (movingHeight K c:ℝ)^2 := by
    unfold movingGain
    field_simp
    ring
  refine ⟨?_,he⟩
  exact (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < 2*c)).mp
    (he.le.trans (movingHeight_spec K c))

theorem movingGain_pos : ∀ᶠ c : ℕ in atTop, 0 < movingGain K c := by
  filter_upwards [eventually_gt_atTop 0,(movingHeight_tendsto K).eventually
    (eventually_gt_atTop 0)] with c hc ht
  unfold movingGain
  positivity

theorem movingGain_dominates (A : ℝ) :
    ∀ᶠ c : ℕ in atTop, A / (c:ℝ) < movingGain K c := by
  have ht : Tendsto (fun c => (movingHeight K c:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (movingHeight_tendsto K)
  filter_upwards [eventually_gt_atTop 0,ht.eventually (eventually_gt_atTop (8*A+1))]
    with c hc h
  have he : 8*A < (movingHeight K c:ℝ)^2 := by
    nlinarith [sq_nonneg ((movingHeight K c:ℝ)-1)]
  rw [movingGain,div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_lt_mul_of_pos_right he (by positivity : (0:ℝ) < c)]

theorem movingGain_scaled_tendsto :
    Tendsto (fun c : ℕ => (c:ℝ) * movingGain K c) atTop atTop := by
  refine tendsto_atTop.2 fun A => ?_
  filter_upwards [eventually_gt_atTop 0, movingGain_dominates K A] with c hc h
  rw [mul_comm]
  exact ((div_lt_iff₀ (by positivity : (0:ℝ) < c)).mp h).le

end FormalDerivativeRiemann.Dedekind
