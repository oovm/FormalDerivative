import FormalDerivativeRiemann.DedekindLogDisplacement

/-! A principal change of fractional ideal translates the norm fibre.
The same multiplier acts on the embedded lattice and on every local scale. -/

namespace FormalDerivativeRiemann.Dedekind

open NumberField NumberField.mixedEmbedding FormalDerivativeElementary
open scoped Classical nonZeroDivisors Real ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {K : Type*} [Field K] [NumberField K]
variable {I J : (FractionalIdeal (𝓞 K)⁰ K)ˣ} {q : K}
open NumberField.Units.dirichletUnitTheorem

theorem fibreGaussian_principal (hq : q ≠ 0)
    (h : J.val = FractionalIdeal.spanSingleton (𝓞 K)⁰ q * I.val)
    {t : ℝ} (ht : 0 < t) (x : logSpace K) (y : mixedSpace K) :
    mixedGaussian (fibreScale I t (displacement (mixedEmbedding K q) + x)) y =
      mixedGaussian (fibreScale J t x) (mixedEmbedding K q * y) := by
  rw [funext (fibreScale_principal hq h ht x), ← mixedGaussian_product]
  simp only [normAtPlace_apply]

theorem fibreTheta_principal (hq : q ≠ 0)
    (h : J.val = FractionalIdeal.spanSingleton (𝓞 K)⁰ q * I.val)
    {t : ℝ} (ht : 0 < t) (x : logSpace K) :
    fibreTheta I t (displacement (mixedEmbedding K q) + x) = fibreTheta J t x := by
  apply add_left_cancel (a := (1 : ℂ))
  unfold fibreTheta
  rw [← idealGaussian_split I _ (fibreScale_pos I t _),
    ← idealGaussian_split J _ (fibreScale_pos J t x),
    ← idealSum_principal hq h (mixedGaussian (fibreScale J t x))]
  exact tsum_congr fun y => fibreGaussian_principal hq h ht x y.val

/-- A single translation works at every positive radial scale. -/
theorem fibreTheta_class_translate (h : ClassGroup.mk K I = ClassGroup.mk K J) :
    ∃ v : logSpace K, ∀ t : ℝ, 0 < t → ∀ x, fibreTheta I t (v + x) = fibreTheta J t x := by
  obtain ⟨q, hq, he⟩ := principal_of_same_class h
  exact ⟨displacement (mixedEmbedding K q), fun _ ht => fibreTheta_principal hq he ht⟩

end FormalDerivativeRiemann.Dedekind
