import FormalDerivativeSzpiro.InsepStrict

/-! A nonconstant j-invariant supplies its own Frobenius descent. -/
namespace FormalDerivative.Szpiro.Insep
open WeierstrassCurve
open scoped Polynomial RatFunc nonZeroDivisors IntermediateField.algebraAdjoinAdjoin
open Polynomial FunctionField

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

theorem elliptic_nonconstant (p : ℕ) [Fact p.Prime] [CharP F p] [CharP K p]
    [PerfectRing F p] (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    (h12 : (12:F) ≠ 0) (E : WeierstrassCurve K) [E.IsElliptic]
    (hj : Transcendental F E.j) :
    (∃ d f, RealizesDivisors F K E d f) ∧
    ∃ (r : ℕ) (j₀ : K), E.j = j₀^(p^r) ∧ D j₀ ≠ 0 ∧
      ∀ d f, RealizesDivisors F K E d f →
        fullDivisorDegree F K d ≤ (↑(p^r) : ℤ) *
          (6 * (fullDivisorDegree F K f + 2 * twoChartArithmeticGenus F K - 2)) := by
  obtain ⟨r,j₀,he,_,hd⟩ := extract_root F K p D hD hDmap hj
  obtain ⟨hex,hbound⟩ := elliptic_power F K p r D hD hDmap h12 E he hd
  exact ⟨hex,r,j₀,he,hd,hbound⟩

end FormalDerivative.Szpiro.Insep
