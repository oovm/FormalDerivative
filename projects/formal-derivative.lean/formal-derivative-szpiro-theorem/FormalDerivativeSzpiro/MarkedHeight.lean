import FormalDerivativeSzpiro.MarkedSum
import Mathlib.NumberTheory.Height.NumberField

/-! All three finite multiplicity sums are bounded by the projective
height of one zero-sum tuple. Heights here are not divided by the degree. -/
namespace FormalDerivative.Szpiro.FieldProfile
open NumberField
open scoped Classical WithZero

variable {K : Type*} [Field K] [NumberField K]
open Height

theorem pole_height {z : K} (hz : z ≠ 0) :
    (∑ᶠ P : Place K, (pole P z : ℝ) * weight P) ≤ logHeight₁ z := by
  have he (P : Place K) : Real.posLog (FinitePlace.mk P z) = (pole P z : ℝ) * weight P := by
    rw [FinitePlace.mk_apply,FinitePlace.norm_embedding',
      WithZeroMulInt.toNNReal_neg_apply _ ((P.valuation K).ne_zero_iff.mpr hz),
      NNReal.coe_zpow,NNReal.coe_natCast,Real.posLog,Real.log_zpow]
    unfold pole ord
    rw [neg_neg,Int.cast_max,Int.cast_zero,max_mul_of_nonneg _ _ (weight_nonneg P),zero_mul]
    rfl
  rw [NumberField.logHeight₁_eq]
  apply le_add_of_nonneg_of_le
  · exact Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) Real.posLog_nonneg
  · let e := (FinitePlace.equivHeightOneSpectrum (K := K)).symm
    exact le_of_eq (finsum_eq_of_bijective e e.bijective fun P => (he P).symm)

namespace Pair
variable (x : Pair K)

def triple : Fin 3 → K := ![x.u^3, -(x.v^2), -(x.u^3-x.v^2)]

private theorem total_ratio {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ P : Place K, ord P b - common P x.u x.v = pole P (a/b)) :
    x.total b ≤ logHeight₁ (a/b) := by
  unfold total mass
  simp_rw [h]
  exact pole_height (div_ne_zero ha hb)

theorem total_le_height :
    x.total (x.u^3) ≤ logHeight x.triple ∧ x.total (x.v^2) ≤ logHeight x.triple ∧
      x.total (x.u^3-x.v^2) ≤ logHeight x.triple := by
  have pair (i j : Fin 3) :
      logHeight₁ (x.triple i / x.triple j) ≤ logHeight x.triple := by
    rw [logHeight₁_div_eq_logHeight]
    have he : ![x.triple i,x.triple j] = x.triple ∘ ![i,j] := by
      funext k
      fin_cases k <;> rfl
    rw [he]
    exact logHeight_comp_le _ _
  have hr (P : Place K) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
      pole P (a/b) = max 0 (ord P b - ord P a) := by
    have h := congrArg (ord P) (div_mul_cancel₀ a hb)
    rw [ord_mul P (div_ne_zero ha hb) hb] at h
    unfold pole
    omega
  have hu := pow_ne_zero 3 x.hu
  have hv := pow_ne_zero 2 x.hv
  refine ⟨(x.total_ratio hv hu ?_).trans ?_, (x.total_ratio hu hv ?_).trans ?_,
    (x.total_ratio hu x.hw ?_).trans ?_⟩
  · intro P
    rw [hr P hv hu,ord_pow P x.hu,ord_pow P x.hv,common]
    norm_num only [Nat.cast_ofNat]
    omega
  · simpa [triple,neg_div] using pair 1 0
  · intro P
    rw [hr P hu hv,ord_pow P x.hu,ord_pow P x.hv,common]
    norm_num only [Nat.cast_ofNat]
    omega
  · simpa [triple,div_neg] using pair 0 1
  · intro P
    simpa only [pole,ord,neg_neg,common] using
      (normalized_j_pole (P.valuation K) (ord_spec P x.hu) (ord_spec P x.hv) (ord_spec P x.hw)).symm
  · have h := pair 0 2
    change logHeight₁ (x.u^3 / -(x.u^3-x.v^2)) ≤ logHeight x.triple at h
    rwa [div_neg,logHeight₁_neg] at h

end Pair
end FormalDerivative.Szpiro.FieldProfile
