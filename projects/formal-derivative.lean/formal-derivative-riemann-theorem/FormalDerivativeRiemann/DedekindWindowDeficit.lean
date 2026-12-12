import FormalDerivativeRiemann.DedekindMomentWindow

/-!
# 有限读数在判据的精确尺度上逼近完整读数
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex Filter Topology Asymptotics MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

noncomputable def windowDeficit (c R : ℝ) (n : ℕ) : ℝ :=
  ((n.factorial:ℝ)/(c-1)^(n+1) - windowMoment K c n) / (n.factorial / R^(n+1))

theorem windowDeficit_gap {c R : ℝ} (hc : 4 < c) (hr : 0 < R) (n : ℕ) :
    windowDeficit K c R n - momentDeficit K c R n ∈
      Set.Icc 0 (R * momentMassTwo K * (R/c)^n) := by
  have hp : 0 < c := by linarith
  rw [windowDeficit, momentDeficit, ← sub_div, sub_sub_sub_cancel_left]
  refine ⟨div_nonneg (sub_nonneg.mpr (windowMoment_le K (by linarith) n)) (by positivity),?_⟩
  refine (div_le_div_of_nonneg_right (windowMoment_error K hc n) (by positivity)).trans ?_
  rw [div_pow, pow_succ]
  have hf : 0 < (n.factorial : ℝ) := by positivity
  exact le_of_eq (by field_simp)

theorem windowDeficit_gap_tendsto {c R : ℝ} (hc : 4 < c) (hr : 0 < R) (hrc : R < c) :
    Tendsto (fun n => windowDeficit K c R n - momentDeficit K c R n) atTop (𝓝 0) := by
  have h : 0 < c := hr.trans hrc
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr.le h.le)
    ((div_lt_one h).mpr hrc)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [mul_zero] using ht.const_mul (R * momentMassTwo K))
    (fun n => (windowDeficit_gap K hc hr n).1) (fun n => (windowDeficit_gap K hc hr n).2)

theorem momentDeficit_rescale {R S : ℝ} (hr : 0 < R) (hs : 0 < S) (c : ℝ) (n : ℕ) :
    momentDeficit K c R n = (R/S)^(n+1) * momentDeficit K c S n := by
  unfold momentDeficit
  rw [div_pow]
  field_simp

theorem windowDeficit_small_of_zero_free
    (h : ∀ ρ : ℂ, 1/2 < ρ.re → ρ ≠ 1 → continuedZeta K ρ ≠ 0)
    {a c : ℝ} (ha : 1/2 < a) (hc : 4 < c) (hac : a < c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, windowDeficit K c (c-a) n < ε := by
  obtain ⟨b,hb,hba⟩ := exists_between ha
  obtain ⟨B,hB⟩ := momentDeficit_of_zero_free K h hb (by linarith : 1 < c) (hba.trans hac)
  have hr := sub_pos.mpr hac
  have hs := sub_pos.mpr (hba.trans hac)
  have hd : 0 < (c-a)/(c-b) := div_pos hr hs
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hd.le
    ((div_lt_one hs).mpr (by linarith))
  have hlim : Tendsto (fun n : ℕ => ((c-a)/(c-b))^(n+1)*B) atTop (𝓝 0) := by
    simpa only [pow_succ,zero_mul] using (ht.mul_const ((c-a)/(c-b))).mul_const B
  have he := windowDeficit_gap_tendsto K hc hr (by linarith)
  filter_upwards [hlim.eventually (gt_mem_nhds (half_pos hε)),
    he.eventually (gt_mem_nhds (half_pos hε))] with n hn hn'
  have hl := mul_le_mul_of_nonneg_left (hB n) (pow_nonneg hd.le (n+1))
  rw [← momentDeficit_rescale K hr hs c n] at hl
  linarith

end FormalDerivativeRiemann.Dedekind
