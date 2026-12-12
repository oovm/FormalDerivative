import FormalDerivativeRiemann.DedekindLinearMultiplicity

/-!
# 将右半带零点的算术障碍分给有理素数和一次素理想分解重数
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Asymptotics Filter
set_option autoImplicit false
set_option maxHeartbeats 600000

variable (K : Type*) [Field K] [NumberField K]

noncomputable def rationalThetaError (n : ℕ) : ℂ := (Chebyshev.theta n : ℂ) - n

theorem degreeOneError_of_two_bounds {a : ℝ}
    (hQ : rationalThetaError =O[atTop] fun n => (n : ℝ)^a)
    (hK : splitBias K =O[atTop] fun n => (n : ℝ)^a) :
    degreeOneError K =O[atTop] fun n => (n : ℝ)^a :=
  (hK.add hQ).congr_left fun n => (degreeOneError_decompose K n).symm

/-- The alternative is chosen before the threshold and the constant: one fixed
sequence fails the bound, not just a different summand at every cutoff. -/
theorem splitBias_or_rational_obstruction {ρ : ℂ}
    (hz : continuedZeta K ρ = 0) (hlt : ρ.re < 1) {a : ℝ} (ha : 1/2 < a) (hρ : a < ρ.re) :
    (¬ (splitBias K =O[atTop] fun n => (n : ℝ)^a)) ∨
      (¬ (rationalThetaError =O[atTop] fun n => (n : ℝ)^a)) := by
  by_cases h : splitBias K =O[atTop] fun n => (n : ℝ)^a
  · exact Or.inr fun hQ => degreeOneError_not_isBigO K hz hlt ha hρ
      (degreeOneError_of_two_bounds K hQ h)
  exact Or.inl h

theorem splitBias_exceeds_of_rational_bound {ρ : ℂ}
    (hz : continuedZeta K ρ = 0) (hlt : ρ.re < 1) {a : ℝ} (ha : 1/2 < a) (hρ : a < ρ.re)
    (hQ : rationalThetaError =O[atTop] fun n => (n : ℝ)^a) (C : ℝ) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ C * (n : ℝ)^a < ‖splitBias K n‖ := by
  by_contra! h
  apply (splitBias_or_rational_obstruction K hz hlt ha hρ).resolve_right (not_not.mpr hQ)
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ)^a)]
  exact h n hn

theorem splitBias_right_half_exclusion
    (hQ : ∀ a : ℝ, 1/2 < a → rationalThetaError =O[atTop] fun n => (n : ℝ)^a)
    (hK : ∀ a : ℝ, 1/2 < a → splitBias K =O[atTop] fun n => (n : ℝ)^a)
    {ρ : ℂ} (hr : 1/2 < ρ.re) (hne : ρ ≠ 1) : continuedZeta K ρ ≠ 0 :=
  degreeOneError_right_half_exclusion K
    (fun a ha => degreeOneError_of_two_bounds K (hQ a ha) (hK a ha)) hr hne

end FormalDerivativeRiemann.Dedekind
