import Mathlib.NumberTheory.LSeries.Dirichlet
import FormalDerivativeRiemann.DedekindThreePoint

/-!
# 理想计数去主项后的绝对累计误差
-/

namespace FormalDerivativeRiemann.Dedekind

open Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction NumberField
open scoped nonZeroDivisors
set_option autoImplicit false
set_option maxHeartbeats 900000

variable (K : Type*) [Field K] [NumberField K]


noncomputable def centeredIdeal : ℕ → ℂ :=
  (normCount K : ℕ → ℂ) - (dedekindZeta_residue K : ℂ) • (1 : ℕ → ℂ)

noncomputable def idealError (n : ℕ) : ℂ := ∑ k ∈ Icc 1 n, centeredIdeal K k

theorem centeredIdeal_summable {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (centeredIdeal K) s :=
  ((normCount_summable_iff K).2 hs).sub ((LSeriesSummable_one_iff.mpr hs).smul _)

theorem idealError_mean :
    Tendsto (fun n : ℕ => idealError K n / n) atTop (𝓝 0) := by
  have h := (normCount_mean K).ofReal.sub_const (dedekindZeta_residue K : ℂ)
  rw [sub_self] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have he : ∑ k ∈ Icc 1 n, (‖normCount K k‖ : ℂ) = ∑ k ∈ Icc 1 n, normCount K k := by
    refine sum_congr rfl fun k hk => ?_
    rw [normCount_apply K (Nat.ne_of_gt (mem_Icc.mp hk).1), norm_natCast, ofReal_natCast]
  simp only [idealError, centeredIdeal, Pi.sub_apply, Pi.smul_apply, Pi.one_apply,
    smul_eq_mul, mul_one, sum_sub_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul, ofReal_div, ofReal_sum, ofReal_natCast, he]
  rw [sub_div, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')]

/-- 对累计误差取模再差分，避免对每个理想逐项取绝对值。 -/
noncomputable def errorStep (n : ℕ) : ℂ :=
  (‖idealError K n‖ : ℂ) - ‖idealError K (n-1)‖

theorem errorStep_partial (n : ℕ) :
    ∑ k ∈ Icc 1 n, errorStep K k = (‖idealError K n‖ : ℂ) := by
  induction n with
  | zero => simp [idealError]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n+1), ih, errorStep, Nat.add_sub_cancel]
    ring

theorem errorStep_le (n : ℕ) : ‖errorStep K n‖ ≤ ‖centeredIdeal K n‖ := by
  cases n with
  | zero => simp [errorStep]
  | succ n =>
    have h : idealError K (n+1) = idealError K n + centeredIdeal K (n+1) := by
      exact Finset.sum_Icc_succ_top (by omega : 1 ≤ n+1) _
    rw [errorStep, Nat.add_sub_cancel, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact (abs_norm_sub_norm_le _ _).trans (by rw [h, add_sub_cancel_left])

theorem errorStep_summable {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (errorStep K) s := by
  have h : Summable (LSeries.term (centeredIdeal K) s) := centeredIdeal_summable K hs
  exact h.norm.of_norm_bounded fun n => LSeries.norm_term_le s (errorStep_le K n)

theorem errorStep_mean :
    Tendsto (fun n : ℕ => (∑ k ∈ Icc 1 n, errorStep K k) / n) atTop (𝓝 0) := by
  simpa only [errorStep_partial, norm_div, norm_natCast, norm_zero, ofReal_div,
    ofReal_natCast, ofReal_zero] using (idealError_mean K).norm.ofReal

theorem errorStep_abel :
    Tendsto (fun σ : ℝ => (σ-1) * LSeries (errorStep K) σ) (𝓝[>] 1) (𝓝 0) :=
  LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div (errorStep_mean K)
    (fun _ hs => errorStep_summable K hs)

end FormalDerivativeRiemann.Dedekind
