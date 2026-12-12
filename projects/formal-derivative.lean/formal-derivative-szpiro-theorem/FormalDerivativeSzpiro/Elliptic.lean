import FormalDerivativeSzpiro.PlaceModels
import FormalDerivativeSzpiro.WronskianLocal
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms

/-! Sixfold bound on arbitrary Weierstrass equations with nonzero j-derivative. -/
namespace FormalDerivative.Szpiro

open WeierstrassCurve
open scoped Polynomial RatFunc nonZeroDivisors IntermediateField.algebraAdjoinAdjoin
open Polynomial FunctionField

section Transport

variable {K : Type*} [Field K]

theorem realize_change {A : Type*} [CommRing A] [IsDedekindDomain A]
    [Algebra A K] [IsFractionRing A K] {P : IsDedekindDomain.HeightOneSpectrum A}
    (W : WeierstrassCurve K) (C : VariableChange K) (d f : ℤ) :
    RealizedAt P (C • W) d f ↔ RealizedAt P W d f := by
  constructor
  · rintro ⟨B, hB⟩
    exact ⟨B * C, by rw [mul_smul]; exact hB⟩
  · rintro ⟨B, hB⟩
    exact ⟨B * C⁻¹, by rw [mul_smul, inv_smul_smul]; exact hB⟩

theorem short_equation (W : WeierstrassCurve K) (h12 : (12 : K) ≠ 0) :
    ∃ (C : VariableChange K) (u v : K), C • W = mordellModel u v := by
  have h2 : (2 : K) ≠ 0 := fun h => h12 (by rw [show (12 : K) = 2 * 6 by ring, h, zero_mul])
  have h3 : (3 : K) ≠ 0 := fun h => h12 (by rw [show (12 : K) = 3 * 4 by ring, h, zero_mul])
  let _ := invertibleOfNonzero h2
  let _ := invertibleOfNonzero h3
  obtain ⟨C, hC⟩ := W.exists_variableChange_isShortNF
  let E := C • W
  refine ⟨C, -E.a₄ / 3, E.a₆ / 2, ?_⟩
  change E = _
  have : E.IsShortNF := hC
  ext <;> simp [mordellModel] <;> field_simp

/-- Differentiate the exact identity for the same j, without dividing by a derivative. -/
theorem j_derivative_identity (D : K → K) (hD : IsDerivation D)
    (hconst : D (12^3) = 0) (E : WeierstrassCurve K) [E.IsElliptic]
    (C : VariableChange K) {u v : K} (he : C • E = mordellModel u v) :
    let w := u^3-v^2
    w ≠ 0 ∧ D E.j * w^2 = 12^3 * (w * D (u^3) - u^3 * D w) := by
  let w := u^3-v^2
  have hn := (C • E).isUnit_Δ.ne_zero
  rw [he, mordellModel_discriminant] at hn
  have hw : w ≠ 0 := right_ne_zero_of_mul hn
  have ht : (C • E).j = E.j := by rw [variableChange_j]
  have hj : E.j * w = 12^3 * u^3 := by
    rw [← ht, j_eq, he, mordellModel_discriminant, mordellModel_c₄]
    apply mul_left_cancel₀ hn
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
    unfold w
    ring
  have hd := congrArg D hj
  rw [hD.map_mul, hD.map_mul, hconst] at hd
  refine ⟨hw, ?_⟩
  change D E.j * w^2 = 12^3 * (w * D (u^3) - u^3 * D w)
  linear_combination w * hd - D w * hj

open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum
open scoped WithZero

/-- At all finite places of a number field, including those over 2 and 3,
the pole part of j/1728 survives minimalization up to an explicit error. -/
theorem elliptic_denominator_window (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra R K] [IsFractionRing R K]
    (h12 : (12 : K) ≠ 0) (E : WeierstrassCurve K) [E.IsElliptic]
    (hm : E.IsMinimal R) (hj : E.j ≠ 0) (hj' : E.j ≠ 1728) :
    let V := valuation K (maximalIdeal R)
    let l := -WithZero.log (V 12)
    let n := max 0 (WithZero.log (V (E.j / 1728)))
    let d := -WithZero.log (V E.Δ)
    n - 3*l ≤ d ∧ d ≤ n + 3*l + 11 := by
  let V := valuation K (maximalIdeal R)
  obtain ⟨C, u, v, he⟩ := short_equation E h12
  have hn := (C • E).isUnit_Δ.ne_zero
  rw [he, mordellModel_discriminant] at hn
  have hw := right_ne_zero_of_mul hn
  have ht : (C • E).j = E.j := by rw [variableChange_j]
  have hz : E.j / 1728 = u^3 / (u^3-v^2) := by
    rw [← ht, j_eq, he, mordellModel_discriminant, mordellModel_c₄,
      show (1728 : K) = 12^3 by norm_num]
    field_simp
  have ht0 : (1728 : K) ≠ 0 := by
    rw [show (1728 : K) = 12^3 by norm_num]
    exact pow_ne_zero 3 h12
  have hu : u ≠ 0 := by
    intro h
    exact (div_ne_zero hj ht0) (by simp [hz, h])
  have hv : v ≠ 0 := by
    intro h
    apply hj'
    apply (div_eq_one_iff_eq ht0).mp
    rw [hz, h, zero_pow (by decide : 2 ≠ 0), sub_zero, div_self (pow_ne_zero 3 hu)]
  have ho (x : K) (hx : x ≠ 0) : V x = WithZero.exp (- -WithZero.log (V x)) := by
    rw [neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff V).mpr hx)]
  have he' : C⁻¹ • mordellModel u v = E := by rw [← he, inv_smul_smul]
  have hh := minimal_discriminant_window R (ho 12 h12) (ho u hu) (ho v hv) (ho _ hw)
    C⁻¹ (he'.symm ▸ hm)
  dsimp only at hh ⊢
  rw [he'] at hh
  rw [hz, normalized_j_pole V (ho u hu) (ho v hv) (ho _ hw)]
  exact hh

end Transport

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

theorem realizes_change (W : WeierstrassCurve K) (C : VariableChange K)
    (d f : Place F K →₀ ℤ) :
    RealizesDivisors F K (C • W) d f ↔ RealizesDivisors F K W d f := by
  simp only [RealizesDivisors, realize_change]

/-- The second divisor uses 0,1,2 for good, multiplicative, additive reduction.
The standard identification with an Artin conductor is not used here. -/
theorem elliptic_sixfold (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    (h12 : (12 : F) ≠ 0) (E : WeierstrassCurve K) [E.IsElliptic] (hj : D E.j ≠ 0) :
    (∃ d f, RealizesDivisors F K E d f) ∧
    ∀ d f, RealizesDivisors F K E d f →
      fullDivisorDegree F K d ≤
        6 * (fullDivisorDegree F K f + 2 * twoChartArithmeticGenus F K - 2) := by
  have hk : (12 : K) ≠ 0 := by
    simpa only [map_ofNat] using (_root_.map_ne_zero (algebraMap F K)).mpr h12
  obtain ⟨C, u, v, he⟩ := short_equation E hk
  have hc : D (12^3) = 0 := by
    have hc' := hDmap (Polynomial.C ((12 : F)^3))
    rw [derivative_C, map_zero, map_pow, map_ofNat, map_pow, map_ofNat] at hc'
    exact hc'
  obtain ⟨hw, hd⟩ := j_derivative_identity D hD hc E C he
  have hW := right_ne_zero_of_mul (hd ▸ mul_ne_zero hj (pow_ne_zero 2 hw) :
      (12 : K)^3 * ((u^3-v^2) * D (u^3) - u^3 * D (u^3-v^2)) ≠ 0)
  have hfac := hW
  rw [mordell_wronskian_factor K D hD (u := u) (v := v) rfl] at hfac
  have hu : u ≠ 0 := by intro h; simp [h] at hfac
  have hv : v ≠ 0 := by intro h; simp [h] at hfac
  have h := reduction_sixfold F K D hD hDmap h12 hu hv hw rfl hW
  rw [← he] at h
  simpa only [realizes_change] using h

end FormalDerivative.Szpiro
