import FormalDerivativeRiemann.DedekindBilinearCross

/-! Any integrable majorant that separates the two signs already
costs a quadratic amount on the same real interval. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Filter Topology MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 800000

variable (K : Type*) [Field K] [NumberField K]

theorem bilinear_separate_interval {c : ℝ} (hc : 0 < c) (hk : c < dedekindZeta_residue K) :
    ∀ᶠ x : ℝ in atTop, ∀ g : ℝ → ℝ, IntervalIntegrable g volume x (2*x) →
      (∀ t ∈ Set.Icc x (2*x), |bilinearDiagonal K ⌊t⌋₊| + |bilinearCross K ⌊t⌋₊| ≤ g t) →
      c * x^2 ≤ ∫ t in x..2*x, g t := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (bilinear_opposite_linear K hk)
  filter_upwards [eventually_ge_atTop (N:ℝ),eventually_ge_atTop (2:ℝ)] with x hx h2
  intro g hg hmaj
  have hpoint (t : ℝ) (ht : t ∈ Set.Icc x (2*x)) : c*x ≤ g t := by
    obtain ⟨hd,ho⟩ := hN ⌊t⌋₊ (Nat.le_floor (hx.trans ht.1))
    have hfloor : x ≤ 2 * (⌊t⌋₊:ℝ) := by linarith only [Nat.lt_floor_add_one t,h2,ht.1]
    apply le_trans _ (hmaj t ht)
    linarith only [mul_le_mul_of_nonneg_left hfloor hc.le,hd,ho,
      le_abs_self (bilinearDiagonal K ⌊t⌋₊),neg_le_abs (bilinearCross K ⌊t⌋₊)]
  calc
    c * x^2 = ∫ _t in x..2*x, c*x := by rw [intervalIntegral.integral_const,smul_eq_mul]; ring
    _ ≤ _ := intervalIntegral.integral_mono_on (by linarith : x ≤ 2*x)
      intervalIntegrable_const hg hpoint

end FormalDerivativeRiemann.Dedekind
