import FormalDerivativeRiemann.DedekindMovingGain

/-!
# 三点带宽证书的高度限制
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Polynomial Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Topology

variable (K : Type*) [Field K] [NumberField K]

theorem boxWidth_fifth {T : ℝ} (ht : 0 ≤ T) :
    boxWidth K T * T^5 ≤ 1/32 := by
  have hs : T ≤ Real.sqrt (1+4*T^2) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hl : T^5 ≤ (1+T^2)^2 * Real.sqrt (1+4*T^2) := by
    rw [show T^5 = (T^2)^2 * T by ring]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _)
      hs ht (by positivity)
  refine (mul_le_mul_of_nonneg_left hl (boxWidth_pos K T).le).trans ?_
  exact residueBandWidth_ceiling K ht (fun z hz =>
    ((heightBox_bounds K (2*T)).choose_spec.2 z hz).1)

theorem allowedHeight_ceiling {t c : ℕ} (h : t ∈ allowedHeights K c) :
    16*(t:ℝ)^7 ≤ c := by
  have hh := ((mem_allowedHeights K).mp h).2
  have he := hh.trans (mul_le_mul_of_nonneg_left (min_le_left _ _)
    (by positivity : (0:ℝ) ≤ 2*c))
  have hu := boxWidth_fifth K (Nat.cast_nonneg t)
  nlinarith only [mul_le_mul_of_nonneg_right he (by positivity : (0:ℝ) ≤ (t:ℝ)^5),
    mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) c)]

theorem movingGain_ceiling {c : ℕ} (hc : 0 < c) :
    movingGain K c * (movingHeight K c:ℝ)^5 ≤ 1/128 := by
  have h := ((movingGain_spec K hc).1).trans (min_le_left _ _)
  have hu := boxWidth_fifth K (Nat.cast_nonneg (movingHeight K c))
  nlinarith only [hu,mul_le_mul_of_nonneg_right h
    (by positivity : (0:ℝ) ≤ (movingHeight K c:ℝ)^5)]

theorem movingGain_tendsto_zero : Tendsto (movingGain K) atTop (𝓝 0) := by
  have ht : Tendsto (fun c => (movingHeight K c:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (movingHeight_tendsto K)
  refine tendsto_order.2 ⟨fun a ha => (movingGain_pos K).mono fun _ h => ha.trans h,?_⟩
  intro b hb
  filter_upwards [eventually_gt_atTop 0,ht.eventually (eventually_gt_atTop 1),
    ht.eventually (eventually_gt_atTop (1/b))] with c hc h₁ h₂
  have hh : (movingHeight K c:ℝ) ≤ (movingHeight K c:ℝ)^5 :=
    le_self_pow₀ h₁.le (by decide)
  have hz := (div_lt_iff₀ hb).mp (h₂.trans_le hh)
  by_contra! h
  nlinarith only [hz,movingGain_ceiling K hc,mul_le_mul_of_nonneg_right h
    (by positivity : (0:ℝ) ≤ (movingHeight K c:ℝ)^5)]

end FormalDerivativeRiemann.Dedekind
