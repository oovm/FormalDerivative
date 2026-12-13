import FormalDerivativeRiemann.DedekindUnitIntegral

/-! Reflection permutes the unit lattice. Its pullback preserves the partition
of unity, so averaging the two orientations gives the ordinary cell integral. -/

namespace FormalDerivativeRiemann.Dedekind

open NumberField NumberField.mixedEmbedding FormalDerivativeElementary
open scoped Classical nonZeroDivisors Real ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {K : Type*} [Field K] [NumberField K]
variable (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
open NumberField.Units NumberField.Units.dirichletUnitTheorem MeasureTheory

noncomputable def LogWeight.reflect (b : LogWeight K) : LogWeight K where
  val x := b.val (-x)
  smooth := b.smooth.comp contDiff_neg
  bounded := by
    obtain ⟨C, hC⟩ := b.bounded.exists_norm_le
    apply (Metric.isBounded_closedBall (x := (0 : logSpace K)) (r := C)).subset
    intro x hx
    rw [mem_closedBall_zero_iff]
    simpa only [norm_neg] using hC (-x) hx
  nonneg x := b.nonneg (-x)
  partition x := by
    have h := (Equiv.neg (unitLattice K)).hasSum_iff.mpr (b.partition (-x))
    refine h.congr_fun ?_
    intro l
    simp only [Function.comp_apply, Equiv.neg_apply, Submodule.coe_neg, neg_add]

theorem logWeight_integral_invariant (b c : LogWeight K) {f : logSpace K → ℂ}
    (hf : Continuous f) (hp : ∀ (l : unitLattice K) x, f (l.val + x) = f x) :
    (∫ x, (b.val x : ℂ) * f x) = ∫ x, (c.val x : ℂ) * f x := by
  have hs := ZLattice.isAddFundamentalDomain (basisUnitLattice K) volume
  rw [logWeight_integral_eq_domain b hs hf hp, logWeight_integral_eq_domain c hs hf hp]

theorem logWeight_integral_neg (b : LogWeight K) {f : logSpace K → ℂ}
    (hf : Continuous f) (hp : ∀ (l : unitLattice K) x, f (l.val + x) = f x) :
    (∫ x, (b.val x : ℂ) * f (-x)) = ∫ x, (b.val x : ℂ) * f x := by
  rw [← logWeight_integral_invariant b.reflect b hf hp]
  simpa only [LogWeight.reflect, neg_neg] using
    (integral_neg_eq_self (μ := volume) (fun x => (b.reflect.val x : ℂ) * f x))

theorem fibreAverage_eq_domain (b : LogWeight K) (t : ℝ) {s : Set (logSpace K)}
    (hs : IsAddFundamentalDomain (unitLattice K) s) :
    fibreAverage I b t = ∫ x in s, fibreTheta I t x := by
  have hc := fibreTheta_continuous I t
  have hp := fun (l : unitLattice K) x => fibreTheta_period I t x l
  have hn : Continuous (fun x => fibreTheta I t (-x)) := hc.comp continuous_neg
  simp only [fibreAverage, fibrePair, ← mul_div_assoc, mul_add]
  rw [integral_div, integral_add (logWeight_mul_integrable b hc) (logWeight_mul_integrable b hn),
    logWeight_integral_neg b hc hp, logWeight_integral_eq_domain b hs hc hp]
  ring

theorem fibreDomain_reciprocal {s s' : Set (logSpace K)}
    (hs : IsAddFundamentalDomain (unitLattice K) s)
    (hs' : IsAddFundamentalDomain (unitLattice K) s') {t : ℝ} (ht : 0 < t) :
    (∫ x in s, fibreTheta I (1 / t) x) + (regulator K : ℂ) =
      (t : ℂ) * ((∫ x in s', fibreTheta (tracePartner I) t x) + (regulator K : ℂ)) := by
  obtain ⟨b⟩ := logWeight_nonempty K
  rw [← fibreAverage_eq_domain I b _ hs, ← fibreAverage_eq_domain _ b _ hs']
  exact fibreAverage_regulator I b ht

end FormalDerivativeRiemann.Dedekind
