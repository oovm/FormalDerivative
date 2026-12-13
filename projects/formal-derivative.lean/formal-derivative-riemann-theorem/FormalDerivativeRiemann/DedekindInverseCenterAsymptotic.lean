import FormalDerivativeRiemann.DedekindValuationSandwich

/-!
# 充分大中心上，整数乘积读数的无条件双侧渐近
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Polynomial Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem valuationWindow_inverse_center (K : Type*) [Field K] [NumberField K]
    {P : ℤ[X]} (hm : P.Monic) (hi : Irreducible P)
    (hw : ∀ c : ℝ, 4 < c → ∀ᶠ n in atTop, primeWindowMoment K c n = polynomialWindow P c n)
    {A : ℝ} (hA : 0 < A) :
    ∀ᶠ c : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      |valuationWindow P c n - gainScale c 0 n| ≤ gainScale c (A/c) n := by
  let b := Module.Free.chooseBasis ℤ (𝓞 K)
  have hb : 0 < 2*A := by positivity
  filter_upwards [eventually_ge_atTop 12,
    tendsto_natCast_atTop_atTop.eventually (regularZeta_disks_of_gain K hb),
    tendsto_natCast_atTop_atTop.eventually (tableGain_inverse_center b hb)]
    with c hc hd hl
  obtain ⟨hc',ha,hd⟩ := hd
  have hp : 0 < (c:ℝ) := by linarith
  have hg : 0 < A/(c:ℝ) := by positivity
  have he : 2*A/(c:ℝ) = 2*(A/c) := by ring
  have he' : 2*(2*A)/(c:ℝ) = 4*(A/c) := by ring
  have hh : 2*A/(c:ℝ) < 1/2 := by linarith
  have hu := primeWindow_upper_of_regular_disk K (by linarith : (1:ℝ) < c)
    (by linarith : 0 < (c:ℝ)-1+2*A/c) (by linarith : (c:ℝ)-1+2*A/c < c-1+2*(2*A)/c)
    (by linarith) hd
  apply valuationWindow_sandwich hm hi hc hg (by linarith) hh
  · filter_upwards [hl,hw c hc'] with n hn hw'
    rwa [← hw',primeWindowMoment_eq_table b]
  · filter_upwards [hu,hw c hc'] with n hn hw'
    simpa only [gainScale,add_zero,hw'] using hn

end FormalDerivativeRiemann.Dedekind
