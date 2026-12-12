import FormalDerivativeRiemann.DedekindCompositeMass

/-!
# 只保留范数为有理素数的项；其余各项在任意 b > 1/2 上受控
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex Filter Topology Asymptotics MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

open Finset

noncomputable def primeWindowMoment (c : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ momentWindow c n with j.Prime, momentTerm K c n j

noncomputable def compositeSeries (b : ℝ) : ℝ :=
  ∑' j : ℕ, compositeMass K j / (j:ℝ)^b

theorem primeWindowMoment_le (c : ℝ) (n : ℕ) :
    primeWindowMoment K c n ≤ windowMoment K c n :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j _ _ => momentTerm_nonneg K c n j)

theorem compositeMoment_bound {b c : ℝ} (hbc : b < c) (n j : ℕ) (hj : ¬j.Prime) :
    momentTerm K c n j ≤ (n.factorial:ℝ)/(c-b)^n * (compositeMass K j / (j:ℝ)^b) := by
  by_cases hz : j = 0
  · simp [hz,momentTerm,compositeMass]
  have hp : 0 < (j:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
  have hl : 0 ≤ Real.log j := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz)
  have hd := sub_pos.mpr hbc
  have he := Real.pow_div_factorial_le_exp _ (mul_nonneg hl hd.le) n
  rw [← Real.rpow_def_of_pos hp, Real.rpow_sub hp, mul_pow,
    div_le_div_iff₀ (by positivity) (by positivity)] at he
  simp only [momentTerm,compositeMass,ite_eq_right hz,ite_eq_right hj]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right he (norm_nonneg (normMangoldt K j))]

theorem primeWindowMoment_error {b c : ℝ} (hb : 1/2 < b) (hbc : b < c) (n : ℕ) :
    windowMoment K c n - primeWindowMoment K c n ≤
      (n.factorial:ℝ)/(c-b)^n * compositeSeries K b := by
  have hd := sub_pos.mpr hbc
  have hh := sum_filter_add_sum_filter_not (momentWindow c n) Nat.Prime (momentTerm K c n)
  rw [windowMoment,primeWindowMoment,← hh,add_sub_cancel_left]
  refine (sum_le_sum (fun j hj => compositeMoment_bound K hbc n j (mem_filter.mp hj).2)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left ((compositeMass_summable K hb).sum_le_tsum _
    (fun j _ => div_nonneg (compositeMass_nonneg K j) (by positivity))) (by positivity)

theorem primeWindowMoment_gap_tendsto {a c : ℝ} (ha : 1/2 < a) (hac : a < c) :
    Tendsto (fun n : ℕ => (windowMoment K c n - primeWindowMoment K c n) /
      (n.factorial / (c-a)^(n+1))) atTop (𝓝 0) := by
  obtain ⟨b,hb,hba⟩ := exists_between ha
  have hr := sub_pos.mpr hac
  have hs := sub_pos.mpr (hba.trans hac)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr.le hs.le)
    ((div_lt_one hs).mpr (by linarith))
  have hu : Tendsto (fun n : ℕ => ((c-a)/(c-b))^n * ((c-a)*compositeSeries K b))
      atTop (𝓝 0) := by simpa only [zero_mul] using ht.mul_const ((c-a)*compositeSeries K b)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun n => div_nonneg (sub_nonneg.mpr (primeWindowMoment_le K c n)) (by positivity)) ?_
  intro n
  refine (div_le_div_of_nonneg_right (primeWindowMoment_error K hb (hba.trans hac) n)
    (by positivity)).trans ?_
  simp only [div_pow,pow_succ]
  have hf : 0 < (n.factorial : ℝ) := by positivity
  exact le_of_eq (by field_simp)

end FormalDerivativeRiemann.Dedekind
