import FormalDerivativeRiemann.DedekindLogMoment

/-!
# 实数读数：零点迫使归一化对数矩出现任意大的缺额
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex Filter Topology Asymptotics MeasureTheory
open scoped ComplexOrder
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

noncomputable def momentTerm (c : ℝ) (n j : ℕ) : ℝ :=
  if j = 0 then 0 else (Real.log j)^n * ‖normMangoldt K j‖ / (j:ℝ)^c

theorem logMoment_hasSum {c : ℝ} (hc : 1 < c) (n : ℕ) :
    HasSum (fun j => (momentTerm K c n j : ℂ)) (logMoment K c n) := by
  have hs : LSeriesSummable (LSeries.logMul^[n] (normMangoldt K)) (c:ℂ) :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re (by
      rw [LSeries.abscissaOfAbsConv_logPowMul]; exact mangoldt_abscissa_lt K hc)
  refine hs.hasSum.congr_fun ?_
  intro j
  by_cases hj : j = 0
  · simp [hj,momentTerm]
  have hw : LSeries.logMul^[n] (normMangoldt K) j =
      (Complex.log j)^n * normMangoldt K j := by
    clear hs
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', LSeries.logMul, ih, pow_succ]; ring
  rw [LSeries.term_of_ne_zero hj, hw, momentTerm, ite_eq_right hj, ofReal_div, ofReal_mul,
    ofReal_pow, ofReal_log (Nat.cast_nonneg _), ofReal_cpow (Nat.cast_nonneg _),
    ofReal_natCast, normMangoldt_real]

noncomputable def momentDeficit (c R : ℝ) (n : ℕ) : ℝ :=
  ((n.factorial:ℝ)/(c-1)^(n+1) - ∑' j, momentTerm K c n j) / (n.factorial / R^(n+1))

theorem bufferedReading_nonneg_iff {c R : ℝ} (hc : 1 < c) (hr : 0 < R) (m n : ℕ) :
    0 ≤ iteratedDeriv n (bufferedReading K c R m) 0 ↔ momentDeficit K c R n ≤ m := by
  have hx : logMoment K c n = ((∑' j, momentTerm K c n j : ℝ) : ℂ) := by
    rw [ofReal_tsum, (logMoment_hasSum K hc n).tsum_eq]
  rw [bufferedReading_jet K hc hr, hx, momentDeficit, div_le_iff₀ (by positivity)]
  have ht : (0:ℝ) ≤ (∑' j, momentTerm K c n j) - (n.factorial:ℝ)/(c-1)^(n+1) +
      m * (n.factorial / R^(n+1)) ↔
      (n.factorial:ℝ)/(c-1)^(n+1) - (∑' j, momentTerm K c n j) ≤
      m * (n.factorial / R^(n+1)) := by constructor <;> intro h <;> linarith
  rw [← ht]
  norm_cast

theorem momentDeficit_unbounded {c R : ℝ} (hc : 1 < c) (hr : 0 < R) (hrc : R ≤ c)
    {ρ : ℂ} (hne : ρ ≠ 1) (hz : continuedZeta K ρ = 0) (hd : ‖(c:ℂ)-ρ‖ < R)
    (B : ℝ) : ∃ n : ℕ, B < momentDeficit K c R n := by
  by_contra! h
  obtain ⟨m,hm⟩ := exists_nat_gt B
  have hf := regularZeta_disk_of_buffer K hc hr hrc m
    (fun n => (bufferedReading_nonneg_iff K hc hr m n).mpr ((h n).trans hm.le)) hd
  rw [sub_sub_cancel, (regularZeta_near K hne).eq_of_nhds, hz, mul_zero] at hf
  exact hf rfl

end FormalDerivativeRiemann.Dedekind
