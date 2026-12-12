import FormalDerivativeRiemann.DedekindMomentCriterion

/-!
# 用两种指数权同时控制对数矩的两端
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex Filter Topology Asymptotics MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem momentTerm_summable {c : ℝ} (hc : 1 < c) (n : ℕ) :
    Summable (momentTerm K c n) := by
  simpa only [ofReal_re] using! (Complex.hasSum_re (logMoment_hasSum K hc n)).summable

theorem momentTerm_nonneg (c : ℝ) (n j : ℕ) : 0 ≤ momentTerm K c n j := by
  by_cases hj : j = 0
  · simp [momentTerm,hj]
  have hl : 0 ≤ Real.log j := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj)
  rw [momentTerm, ite_eq_right hj]
  positivity

private theorem two_slope_bound {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) (n : ℕ)
    (ht : (c+2)*x ≤ n*Real.log 2 ∨ n*Real.log 2 ≤ (c/2-2)*x) :
    (c*x)^n * Real.exp (2*x) ≤ n.factorial * Real.exp (c*x) := by
  have hf : 0 < (n.factorial:ℝ) := by positivity
  have h2 : Real.exp (n*Real.log 2) = 2^n := by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2)]
  rcases ht with h | h
  · have he := (div_le_iff₀ hf).mp
      (Real.pow_div_factorial_le_exp _ (show 0 ≤ 2*(c*x) by positivity) n)
    have hh : Real.exp (2*(c*x)) * Real.exp (2*x) ≤ 2^n * Real.exp (c*x) := by
      rw [← h2, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      linarith
    rw [mul_pow] at he
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^n by positivity)
    calc
      _ = (2^n*(c*x)^n) * Real.exp (2*x) := by ring
      _ ≤ (Real.exp (2*(c*x))*n.factorial)*Real.exp (2*x) :=
        mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
      _ = (Real.exp (2*(c*x))*Real.exp (2*x))*n.factorial := by ring
      _ ≤ (2^n*Real.exp (c*x))*n.factorial := mul_le_mul_of_nonneg_right hh hf.le
      _ = _ := by ring
  · have he := (div_le_iff₀ hf).mp
      (Real.pow_div_factorial_le_exp _ (show 0 ≤ c*x/2 by positivity) n)
    have hh : 2^n * Real.exp (c*x/2) * Real.exp (2*x) ≤ Real.exp (c*x) := by
      rw [← h2, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      linarith
    calc
      _ = 2^n * (c*x/2)^n * Real.exp (2*x) := by rw [← mul_pow]; ring_nf
      _ ≤ 2^n * (Real.exp (c*x/2)*n.factorial) * Real.exp (2*x) := by gcongr
      _ = n.factorial * (2^n * Real.exp (c*x/2) * Real.exp (2*x)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hh hf.le

theorem momentTerm_tail {c : ℝ} (hc : 0 < c) (n j : ℕ)
    (ht : (c+2)*Real.log j ≤ n*Real.log 2 ∨ n*Real.log 2 ≤ (c/2-2)*Real.log j) :
    momentTerm K c n j ≤ (n.factorial:ℝ) / c^n * momentTerm K 2 0 j := by
  by_cases hj : j = 0
  · simp [hj,momentTerm]
  have hj' : 0 < (j:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj)
  have hl := Real.log_nonneg (show (1:ℝ) ≤ j by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj)
  have he := two_slope_bound hc hl n ht
  rw [mul_pow, mul_comm 2 (Real.log j), mul_comm c (Real.log j),
    ← Real.rpow_def_of_pos hj', ← Real.rpow_def_of_pos hj'] at he
  simp only [momentTerm, ite_eq_right hj, pow_zero, one_mul]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right he (norm_nonneg (normMangoldt K j))]

end FormalDerivativeRiemann.Dedekind
