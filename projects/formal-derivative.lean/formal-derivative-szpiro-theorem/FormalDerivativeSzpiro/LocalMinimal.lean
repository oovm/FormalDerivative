import FormalDerivativeSzpiro.MinimalOrders
import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
import Mathlib.Tactic

/-! Minimality against all integral changes of Weierstrass variables. -/
namespace FormalDerivative.Szpiro

open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum WeierstrassCurve
open scoped WithZero

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

private lemma small_scale {v : ℤᵐ⁰} (hv : v < 1) :
    v ≤ WithZero.exp (-1 : ℤ) := by
  by_cases h : v = 0
  · simp [h]
  rw [← WithZero.exp_log h] at hv ⊢
  rw [WithZero.exp_lt_one_iff] at hv
  rw [WithZero.exp_le_exp]
  omega

/-- An integral model with either invariant below its scaling threshold
is minimal among *all* integral Weierstrass models in its orbit. -/
theorem minimal_of_invariant (W : WeierstrassCurve K) [W.IsIntegral R]
    (h : WithZero.exp (-4 : ℤ) < valuation K (maximalIdeal R) W.c₄ ∨
         WithZero.exp (-6 : ℤ) < valuation K (maximalIdeal R) W.c₆) :
    W.IsMinimal R := by
  refine ⟨⟨by simpa only [one_smul] using (inferInstance : W.IsIntegral R), ?_⟩⟩
  intro C hi _
  let v := valuation K (maximalIdeal R)
  have : (C • W).IsIntegral R := hi
  have hu : 1 ≤ v (C.u : K) := by
    by_contra! hc
    have hs := small_scale hc
    rcases h with h | h
    · have h4 : v (C • W).c₄ ≤ 1 := by
        rw [← integralModel_c₄_eq R (C • W)]
        exact valuation_le_one _ _
      have he : W.c₄ = (C.u : K)^4 * (C • W).c₄ := by
        rw [variableChange_c₄, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
      apply (not_le.mpr h)
      change v W.c₄ ≤ _
      rw [he, map_mul, map_pow]
      have hp := pow_le_pow_left₀ (show 0 ≤ v (C.u : K) from zero_le) hs 4
      exact (mul_le_of_le_one_right zero_le h4).trans (hp.trans_eq (by
        rw [← WithZero.exp_nsmul]; norm_num))
    · have h6 : v (C • W).c₆ ≤ 1 := by
        rw [← integralModel_c₆_eq R (C • W)]
        exact valuation_le_one _ _
      have he : W.c₆ = (C.u : K)^6 * (C • W).c₆ := by
        rw [variableChange_c₆, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
      apply (not_le.mpr h)
      change v W.c₆ ≤ _
      rw [he, map_mul, map_pow]
      have hp := pow_le_pow_left₀ (show 0 ≤ v (C.u : K) from zero_le) hs 6
      exact (mul_le_of_le_one_right zero_le h6).trans (hp.trans_eq (by
        rw [← WithZero.exp_nsmul]; norm_num))
  dsimp only
  rw [one_smul]
  change (valuation_Δ_aux R (C • W)).val ≤ (valuation_Δ_aux R W).val
  rw [valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral,
    variableChange_Δ, map_mul, map_pow, Units.val_inv_eq_inv_val, map_inv₀]
  exact mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le (inv_le_one_of_one_le₀ hu))

/-- Relate the local charge in the divisor proof to mathlib's three
reduction predicates. The numerical Artin conductor formula is separate. -/
theorem reduction_of_orders (W : WeierstrassCurve K) [W.IsIntegral R]
    {a b d : ℤ}
    (h4 : valuation K (maximalIdeal R) W.c₄ = WithZero.exp (-a))
    (h6 : valuation K (maximalIdeal R) W.c₆ = WithZero.exp (-b))
    (hd : valuation K (maximalIdeal R) W.Δ = WithZero.exp (-d))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hmin : min (3*a) (2*b) < 12)
    (hc : min (3*a) (2*b) ≤ d)
    (hrel : 0 < d → (0 < a ↔ 0 < b)) :
    W.IsMinimal R ∧
    (orderCharge d (min (3*a) (2*b)) = 0 ↔ W.HasGoodReduction R) ∧
    (orderCharge d (min (3*a) (2*b)) = 1 ↔ W.HasMultiplicativeReduction R) ∧
    (orderCharge d (min (3*a) (2*b)) = 2 ↔ W.HasAdditiveReduction R) := by
  have hm : W.IsMinimal R := minimal_of_invariant R W (by
    rw [h4, h6, WithZero.exp_lt_exp, WithZero.exp_lt_exp]
    omega)
  refine ⟨hm, ?_⟩
  rw [hasGoodReduction_iff, hasMultiplicativeReduction_iff, hasAdditiveReduction_iff,
    h4, hd]
  simp only [hm, true_and, WithZero.exp_lt_one_iff, WithZero.exp_eq_one, orderCharge]
  by_cases h : 0 < d
  · specialize hrel h
    split_ifs <;> omega
  · split_ifs <;> omega

end FormalDerivative.Szpiro
