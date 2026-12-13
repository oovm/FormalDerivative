import FormalDerivativeElementary.TraceGaussian
import FormalDerivativeElementary.TraceFrequency
import Mathlib.MeasureTheory.Integral.Pi

/-! Fourier transform of the mixed Gaussian at arbitrary positive archimedean scales. -/
namespace FormalDerivativeElementary

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory Finset
open scoped Classical nonZeroDivisors
set_option autoImplicit false
set_option maxHeartbeats 1050000

variable {K : Type*} [Field K] [NumberField K]

noncomputable def mixedGaussian (a : InfinitePlace K → ℝ) (x : mixedSpace K) : ℂ :=
  (∏ w : {w : InfinitePlace K // IsReal w}, realGaussian (a w.val) (x.1 w)) *
    ∏ w : {w : InfinitePlace K // IsComplex w}, complexGaussian (a w.val) (x.2 w)

noncomputable def archScale (a : InfinitePlace K → ℝ) : ℝ :=
  ∏ w, a w ^ mult w

theorem tracePhase_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    tracePhase (∑ i ∈ s, f i) = ∏ i ∈ s, tracePhase (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [tracePhase]
  | @insert i s hi ih => rw [sum_insert hi, prod_insert hi, tracePhase_add, ih]

theorem archScale_pos {a : InfinitePlace K → ℝ} (ha : ∀ w, 0 < a w) : 0 < archScale a :=
  Finset.prod_pos fun w _ => pow_pos (ha w) _

theorem mixedGaussian_fourier {a : InfinitePlace K → ℝ} (ha : ∀ w, 0 < a w)
    (y : mixedSpace K) :
    (∫ x : mixedSpace K, tracePhase (traceReadout y x) * mixedGaussian a x) =
      ((2 : ℂ)^nrComplexPlaces K * (archScale a : ℂ))⁻¹ * mixedGaussian a⁻¹ y := by
  let R := {w : InfinitePlace K // IsReal w}
  let S := {w : InfinitePlace K // IsComplex w}
  let f := fun (w : R) (x : ℝ) => tracePhase (x*y.1 w) * realGaussian (a w.val) x
  let g := fun (w : S) (z : ℂ) => tracePhase (2 * (z*y.2 w).re) * complexGaussian (a w.val) z
  have he (x : mixedSpace K) : tracePhase (traceReadout y x) * mixedGaussian a x =
      (∏ w : R, f w (x.1 w)) * ∏ w : S, g w (x.2 w) := by
    change tracePhase (mixedTrace (x*y)) * mixedGaussian a x = _
    simp only [mixedTrace, tracePhase_add, tracePhase_sum, mixedGaussian, f, g,
      Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, prod_mul_distrib]
    exact mul_mul_mul_comm _ _ _ _
  simp_rw [he]
  rw [Measure.volume_eq_prod, integral_prod_mul (fun x : R → ℝ => ∏ w, f w (x w))
    (fun x : S → ℂ => ∏ w, g w (x w)),
    integral_fintype_prod_volume_eq_prod (E := fun _ : R => ℝ) f,
    integral_fintype_prod_volume_eq_prod (E := fun _ : S => ℂ) g]
  have hr (w : R) : (∫ x, f w x) = (a w.val : ℂ)⁻¹ * realGaussian (a w.val)⁻¹ (y.1 w) :=
    realGaussian_integral (ha w.val) _
  have hc (w : S) : (∫ x, g w x) =
      (2 * (a w.val : ℂ)^2)⁻¹ * complexGaussian (a w.val)⁻¹ (y.2 w) :=
    complexGaussian_integral (ha w.val) _
  simp_rw [hr, hc]
  rw [prod_mul_distrib, prod_mul_distrib, mul_mul_mul_comm]
  congr 1
  rw [prod_inv_distrib, prod_inv_distrib, ← mul_inv, prod_mul_distrib, prod_const, card_univ]
  unfold archScale
  rw [prod_eq_prod_mul_prod]
  simp only [mult_isReal, mult_isComplex, pow_one, Complex.ofReal_mul, Complex.ofReal_prod,
    Complex.ofReal_pow]
  rw [mul_left_comm]

theorem mixedGaussian_integrable {a : InfinitePlace K → ℝ} (ha : ∀ w, 0 < a w)
    (y : mixedSpace K) :
    Integrable (fun x => tracePhase (traceReadout y x) * mixedGaussian a x) := by
  by_contra h
  have hn : mixedGaussian a⁻¹ y ≠ 0 := by
    unfold mixedGaussian realGaussian complexGaussian
    exact mul_ne_zero (prod_ne_zero_iff.mpr fun _ _ => Complex.exp_ne_zero _)
      (prod_ne_zero_iff.mpr fun _ _ => Complex.exp_ne_zero _)
  have he := mixedGaussian_fourier ha y
  rw [integral_undef h] at he
  exact (mul_ne_zero (inv_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero)
    (Complex.ofReal_ne_zero.mpr (archScale_pos ha).ne'))) hn) he.symm

end FormalDerivativeElementary
