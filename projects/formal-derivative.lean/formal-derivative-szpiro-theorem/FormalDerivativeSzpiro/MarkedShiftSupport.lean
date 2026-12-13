import FormalDerivativeSzpiro.MarkedInverseCredits
import FormalDerivativeSzpiro.MarkedPrimeStep

/-! For translates by a natural number the pole support is fixed or
shrinks. Only the zero support needs the height of the translate. -/

namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height Filter
open scoped Classical WithZero
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K : Type*} [Field K] [NumberField K]

theorem chartRad_mul_le {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    chartRad (a*b) ≤ chartRad a + chartRad b := by
  rw [chartRad,chartRad,chartRad,← finsum_add_distrib (firstLayer_terms ha) (firstLayer_terms hb)]
  refine finsum_le_finsum (firstLayer_terms (mul_ne_zero ha hb))
    ((firstLayer_terms ha).add (firstLayer_terms hb)) fun P => ?_
  change firstLayer P (a*b) ≤ firstLayer P a + firstLayer P b
  simp only [firstLayer,map_mul]
  have hw := weight_nonneg P
  by_cases h₁ : 1 < P.valuation K a
  · rw [ite_eq_left h₁]
    split_ifs <;> linarith only [hw]
  by_cases h₂ : 1 < P.valuation K b
  · rw [ite_eq_left h₂]
    split_ifs <;> linarith only [hw]
  have hm := (mul_le_of_le_one_right (show 0 ≤ P.valuation K a from zero_le) (le_of_not_gt h₂)).trans
    (le_of_not_gt h₁)
  rw [ite_eq_right hm.not_gt,ite_eq_right h₁,ite_eq_right h₂,add_zero]

theorem traceSupport_mul_le {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    traceSupport (a*b) ≤ traceSupport a + traceSupport b := by
  unfold traceSupport
  rw [mul_inv]
  linarith only [chartRad_mul_le ha hb,chartRad_mul_le (inv_ne_zero ha) (inv_ne_zero hb)]

theorem traceSupport_neg_power (x : K) {n : ℕ} (hn : 0 < n) :
    traceSupport (-(x^n)) = traceSupport x := by
  have neg (y : K) : chartRad (-y) = chartRad y := by
    exact finsum_congr fun P => by simp only [firstLayer,Valuation.map_neg]
  rw [traceSupport,inv_neg,neg,neg,← inv_pow,chartRad_pos_power _ hn,chartRad_pos_power _ hn,
    traceSupport]

theorem traceSupport_shift_le {a : K} (ha : a ≠ 0) (n : ℕ) (hn : (n:K)+a ≠ 0) :
    traceSupport ((n:K)+a) ≤ logHeight₁ (n:K) +
      (logHeight₁ a + totalWeight K * Real.log 2 + chartRad a) := by
  have hp : chartRad ((n:K)+a) ≤ chartRad a := by
    refine finsum_le_finsum (firstLayer_terms hn) (firstLayer_terms ha) fun P => ?_
    unfold firstLayer
    have hw := weight_nonneg P
    split_ifs with h h₁ <;> try linarith only [hw]
    exact (h.not_ge ((P.valuation K).map_add_le (power_nat_integral P n) (le_of_not_gt h₁))).elim
  have hz := repeat_nonneg ((n:K)+a)⁻¹
  rw [repeat_eq (inv_ne_zero hn),logHeight₁_inv] at hz
  rw [traceSupport]
  linarith only [hp,hz,logHeight₁_add_le (n:K) a]

theorem nat_height_formula (K : Type*) [Field K] [NumberField K] {n : ℕ} (hn : 0 < n) :
    logHeight₁ (n:K) = totalWeight K * Real.log n := by
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hf (P : Place K) : Real.posLog (FinitePlace.mk P (n:K)) = 0 := by
    have h0 : (n:K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have h := power_nat_integral P n
    rw [ord_spec P h0,← WithZero.exp_zero,WithZero.exp_le_exp] at h
    rw [Real.posLog,finite_log_eq P h0,max_eq_left]
    exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) (weight_nonneg P)
  rw [← sum_positive,placeSum,totalWeight_eq_sum_mult,Nat.cast_sum,Finset.sum_mul]
  rw [show (∑ᶠ P : Place K, Real.posLog ((FinitePlace.mk P).val (n:K))) = 0 from
    finsum_eq_zero_of_forall_eq_zero hf,add_zero]
  refine Finset.sum_congr rfl fun v _ => ?_
  change (v.mult:ℝ) * Real.posLog (v (n:K)) = _
  rw [v.map_natCast,Real.posLog_eq_log (by rwa [abs_of_nonneg (Nat.cast_nonneg n)])]

end FormalDerivative.Szpiro.FieldProfile.Line
