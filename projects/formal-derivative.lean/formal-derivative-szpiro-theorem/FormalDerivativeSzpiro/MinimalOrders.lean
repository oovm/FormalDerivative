import FormalDerivativeSzpiro.GeneralField

/-!
# Minimal orders of the short Mordell model

For u³ − v² = w, divide the local coefficients by weights (4, 6, 12).
The normalized orders are nonnegative even at poles. The two reduced
divisors below record bad and additive places in residue characteristic
away from 2 and 3. Identification with the Artin conductor is separate.
-/

namespace FormalDerivative.Szpiro

open scoped Polynomial RatFunc nonZeroDivisors IntermediateField.algebraAdjoinAdjoin
open Polynomial FunctionField

/-- A place contributes once for a positive discriminant order and once
more for a positive common order of the normalized coefficients. -/
def orderCharge (d r : ℤ) : ℤ :=
  (if d = 0 then 0 else 1) + (if r = 0 then 0 else 1)

/-- The local estimate uses only integrality, minimal scaling, and the
valuation inequality for the difference. In particular, it allows poles. -/
theorem minimal_order_budget (a b c : ℤ) (hc : min (3*a) (2*b) ≤ c) :
    let m := min (3*a) (2*b)
    let q := m / 12
    m + (if 3*a = 2*b ∧ 2*b = c then 0 else 1) ≤
      a + b + 2*q + orderCharge (c - 12*q) (m - 12*q) := by
  dsimp only [orderCharge]
  split_ifs <;> omega

/-- The largest integral scaling exponent, including negative exponents. -/
theorem maximal_integral_scale (a b k : ℤ) :
    k ≤ min (3*a) (2*b) / 12 ↔ 4*k ≤ a ∧ 6*k ≤ b := by
  omega

/-- Rescaling a short model changes neither of the two reduced supports
nor the normalized discriminant order. -/
theorem order_scale_invariant (a b c k : ℤ) :
    let m := min (3*a) (2*b)
    let n := min (3*(a + 4*k)) (2*(b + 6*k))
    (c + 12*k - 12*(n/12), n - 12*(n/12)) =
      (c - 12*(m/12), m - 12*(m/12)) := by
  dsimp only
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

noncomputable section

/-- Common order before minimalization. -/
def mordellMin (u v w : K) : Place F K →₀ ℤ :=
  divisorMin F K (trueDivisorFinsupp F K (u^3))
    (trueDivisorFinsupp F K (-v^2)) (trueDivisorFinsupp F K w)

/-- A divisor of local scalings; no global uniformizer is chosen. -/
def modelScale (u v w : K) : Place F K →₀ ℤ :=
  (mordellMin F K u v w).mapRange (fun m => m / 12) (by decide)

def shortDiscriminant (u v w : K) : Place F K →₀ ℤ :=
  trueDivisorFinsupp F K w - (12 : ℕ) • modelScale F K u v w

def shortCommon (u v w : K) : Place F K →₀ ℤ :=
  mordellMin F K u v w - (12 : ℕ) • modelScale F K u v w

def shortBadDivisor (u v w : K) : Place F K →₀ ℤ :=
  divisorRadical F K (shortDiscriminant F K u v w) +
    divisorRadical F K (shortCommon F K u v w)

variable {u v w : K}

theorem mordellMin_apply (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (he : u^3 - v^2 = w) (P : Place F K) :
    mordellMin F K u v w P =
      min (3 * trueDivisorFinsupp F K u P) (2 * trueDivisorFinsupp F K v P) := by
  rw [mordellMin, divisorMin_mordell_apply F K hu hv hw he,
    trueDivisorFinsupp_neg F K (pow_ne_zero 2 hv),
    trueDivisorFinsupp_pow F K hu, trueDivisorFinsupp_pow F K hv]
  simp only [Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]

theorem short_orders (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (he : u^3 - v^2 = w) (P : Place F K) :
    0 ≤ shortCommon F K u v w P ∧ shortCommon F K u v w P < 12 ∧
      shortCommon F K u v w P ≤ shortDiscriminant F K u v w P := by
  have hh := trueDivisor_w_ge_min F K hu hv hw he P
  simp only [shortCommon, shortDiscriminant, modelScale, Finsupp.mapRange_apply,
    Finsupp.sub_apply, Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_ofNat,
    mordellMin, divisorMin_mordell_apply F K hu hv hw he]
  omega

theorem minimal_divisor_budget (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (he : u^3 - v^2 = w) :
    minOrderDegree F K (u^3) (-v^2) w + spreadSupportDegree F K (u^3) (-v^2) w ≤
      2 * fullDivisorDegree F K (modelScale F K u v w) +
      fullDivisorDegree F K (shortBadDivisor F K u v w) := by
  rw [minOrderDegree, spreadSupportDegree_eq_radicalDegree]
  have h := fullDivisorDegree_le_of_apply_le F K
    (D := mordellMin F K u v w + divisorRadical F K
      (divisorSpread F K (trueDivisorFinsupp F K (u^3))
        (trueDivisorFinsupp F K (-v^2)) (trueDivisorFinsupp F K w)))
    (E := trueDivisorFinsupp F K u + trueDivisorFinsupp F K v +
      (2 : ℕ) • modelScale F K u v w + shortBadDivisor F K u v w) (by
      intro P
      have hh := trueDivisor_w_ge_min F K hu hv hw he P
      simp only [Finsupp.add_apply, shortBadDivisor, divisorRadical_apply,
        divisorSpread_eq_zero_iff, shortDiscriminant, shortCommon, modelScale,
        Finsupp.mapRange_apply, Finsupp.sub_apply, mordellMin_apply F K hu hv hw he,
        trueDivisorFinsupp_neg F K (pow_ne_zero 2 hv), trueDivisorFinsupp_pow F K hu,
        trueDivisorFinsupp_pow F K hv, Finsupp.smul_apply, nsmul_eq_mul,
        Nat.cast_ofNat] at hh ⊢
      exact minimal_order_budget _ _ _ hh)
  have du : fullDivisorDegree F K (trueDivisorFinsupp F K u) = 0 :=
    trueDivisorDegree_eq_zero F K hu
  have dv : fullDivisorDegree F K (trueDivisorFinsupp F K v) = 0 :=
    trueDivisorDegree_eq_zero F K hv
  simpa only [fullDivisorDegree_add, fullDivisorDegree_nsmul, du, dv,
    mordellMin, zero_add, Nat.cast_ofNat] using h

/-- Sixfold bound for normalized short-model orders on both charts.
The only differential hypothesis on the triple is the nonzero Wronskian. -/
theorem short_model_sixfold (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (he : u^3 - v^2 = w)
    (hW : w * D (u^3) - u^3 * D w ≠ 0) :
    fullDivisorDegree F K (shortDiscriminant F K u v w) ≤
      6 * (fullDivisorDegree F K (shortBadDivisor F K u v w) +
        2 * twoChartArithmeticGenus F K - 2) := by
  have hb := (mason_mordell_triple F K D hD hDmap hu hv hw he hW).trans
    (minimal_divisor_budget F K hu hv hw he)
  have dw : fullDivisorDegree F K (trueDivisorFinsupp F K w) = 0 :=
    trueDivisorDegree_eq_zero F K hw
  rw [shortDiscriminant, fullDivisorDegree_sub, fullDivisorDegree_nsmul, dw]
  push_cast
  linarith

end
end FormalDerivative.Szpiro
