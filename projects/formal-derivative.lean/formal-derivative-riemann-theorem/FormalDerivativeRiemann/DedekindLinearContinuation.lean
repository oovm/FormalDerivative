import FormalDerivativeRiemann.DedekindLinearCorrection

/-! The degree-one prime weights with their exact reciprocal correction continue through the half-strip. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

noncomputable def linearLogWeight (n : ℕ) : ℝ :=
  if n.Prime then (linearMultiplicity K n : ℝ) * Real.log n * ((n:ℝ)-1)/(n:ℝ)^2 else 0

noncomputable def linearContinuation (w : ℂ) : ℂ :=
  -logDeriv (continuedZeta K) w - LSeries (linearCorrection K) w

theorem linearLogWeight_term (s : ℂ) (n : ℕ) :
    (linearLogWeight K n : ℂ) * Complex.exp (-s * Real.log n) =
      LSeries.term (normMangoldt K) (s+1) n - LSeries.term (linearCorrection K) (s+1) n := by
  by_cases hn : n = 0
  · simp [hn,linearLogWeight]
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
  by_cases hp : n.Prime
  · have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn
    have hm : normMangoldt K n = (linearMultiplicity K n : ℂ) * (Real.log n : ℂ) := by
      rw [← normMangoldt_real K n, normMangoldt_at_prime K hp,ofReal_mul,ofReal_natCast]
    have hc : (n:ℂ)^s = Complex.exp (s * Real.log n) := by
      rw [Complex.cpow_def_of_ne_zero hn', mul_comm,Complex.ofReal_log (Nat.cast_nonneg n),
        Complex.ofReal_natCast]
    rw [linearLogWeight,ite_eq_left hp,linearCorrection,ite_eq_left hp,hm,
      Complex.cpow_add s 1 hn',Complex.cpow_one,hc,neg_mul,Complex.exp_neg]
    rw [ofReal_div,ofReal_mul,ofReal_mul,ofReal_sub,ofReal_pow,ofReal_natCast,ofReal_natCast,ofReal_one]
    field_simp
  · simp only [linearLogWeight,linearCorrection,ite_eq_right hp,ofReal_zero,zero_mul,sub_self]

theorem linearLogWeight_hasSum {s : ℂ} (hs : 0 < s.re) :
    HasSum (fun n : ℕ => (linearLogWeight K n : ℂ) * Complex.exp (-s * Real.log n))
      (linearContinuation K (s+1)) := by
  have hw : 1 < (s+1).re := by rw [add_re,one_re]; linarith
  have h := HasSum.sub (continued_logDeriv_series K hw)
    (linearCorrection_summable K (w := s+1) (by linarith)).hasSum
  exact h.congr_fun (linearLogWeight_term K s)

theorem linearContinuation_meromorphic {w : ℂ} (hw : 1/2 < w.re) :
    MeromorphicAt (linearContinuation K) w := by
  have hz : MeromorphicAt (continuedZeta K) w := by
    by_cases h : w = 1
    · exact h.symm ▸ continuedZeta_meromorphic_one K
    exact (continuedZeta_analytic K w ⟨by linarith,h⟩).meromorphicAt
  exact hz.logDeriv.neg.sub (linearCorrection_analytic K hw).meromorphicAt

end FormalDerivativeRiemann.Dedekind
