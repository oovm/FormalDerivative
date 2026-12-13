import FormalDerivativeRiemann.DedekindTerminalRemainder

/-! The moving terminal block alone exceeds every subquadratic
interval budget. The lower bound is uniform in the real starting point. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Filter Topology MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 850000

variable (K : Type*) [Field K] [NumberField K]

theorem terminal_interval_lower {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) {C : ℝ} (hc : 0 < C) :
    ∀ᶠ x : ℝ in atTop, ∀ g : ℝ → ℝ, IntervalIntegrable g volume x (2*x) →
      (∀ t ∈ Set.Icc x (2*x), terminalMass K ⌊t⌋₊ ≤ g t) →
      C * x^(1+a) ≤ ∫ t in x..2*x, g t := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (terminalMass_exceeds K ha' (C * (2:ℝ)^a))
  filter_upwards [eventually_ge_atTop (N:ℝ),eventually_ge_atTop (2:ℝ)] with x hx h2
  intro g hg hmaj
  have hx' : 0 < x := by linarith
  have hpoint (t : ℝ) (ht : t ∈ Set.Icc x (2*x)) : C*x^a ≤ g t := by
    have hfloor : x ≤ 2 * (⌊t⌋₊:ℝ) := by linarith only [Nat.lt_floor_add_one t,h2,ht.1]
    have h := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx'.le hfloor ha) hc.le
    rw [Real.mul_rpow (by norm_num) (by positivity),← mul_assoc] at h
    exact (h.trans (hN ⌊t⌋₊ (Nat.le_floor (hx.trans ht.1))).le).trans (hmaj t ht)
  calc
    C * x^(1+a) = ∫ _t in x..2*x, C*x^a := by
      rw [intervalIntegral.integral_const,smul_eq_mul,Real.rpow_add hx',Real.rpow_one]
      ring
    _ ≤ _ := intervalIntegral.integral_mono_on (by linarith : x ≤ 2*x)
      intervalIntegrable_const hg hpoint

end FormalDerivativeRiemann.Dedekind
