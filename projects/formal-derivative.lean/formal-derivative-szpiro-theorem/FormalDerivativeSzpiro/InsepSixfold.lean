import FormalDerivativeSzpiro.InsepRoot

/-! Sixfold bound from a separable Frobenius root of the j-invariant. -/
namespace FormalDerivative.Szpiro.Insep
open WeierstrassCurve
open scoped Polynomial RatFunc nonZeroDivisors IntermediateField.algebraAdjoinAdjoin
open Polynomial FunctionField

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

/-- The inseparable multiplier acts on the entire right side. A given
root of j suffices; the coefficients of E need not be powers. -/
theorem elliptic_power (p r : ℕ) [Fact p.Prime] [CharP K p]
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    (h12 : (12:F) ≠ 0) (E : WeierstrassCurve K) [E.IsElliptic] {j₀ : K}
    (hj : E.j = j₀^(p^r)) (hsep : D j₀ ≠ 0) :
    (∃ d f, RealizesDivisors F K E d f) ∧
    ∀ d f, RealizesDivisors F K E d f →
      fullDivisorDegree F K d ≤ (↑(p^r) : ℤ) *
        (6 * (fullDivisorDegree F K f + 2 * twoChartArithmeticGenus F K - 2)) := by
  have hk : (12:K) ≠ 0 := by
    simpa only [map_ofNat] using (_root_.map_ne_zero (algebraMap F K)).mpr h12
  have pp : p.Prime := Fact.out
  have hcp : Nat.Coprime 12 (p^r) := by
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.symm
    rw [pp.coprime_iff_not_dvd,← CharP.cast_eq_zero_iff K p]
    simpa using hk
  have ho : Odd (p^r) := Nat.coprime_two_left.mp (hcp.of_dvd_left (by decide))
  have hco : IsCoprime (12:ℤ) (↑(p^r):ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime]
    simpa using hcp
  have hq : 0 < p^r := pow_pos pp.pos _
  have h0 : D 0 = 0 := by simpa using hDmap 0
  have h1 : D 1728 = 0 := by
    have h := hDmap (Polynomial.C (1728:F))
    rw [derivative_C,map_zero,map_ofNat,map_ofNat] at h
    exact h
  have hz : j₀ ≠ 0 := fun h => hsep (h.symm ▸ h0)
  have hz' : j₀ ≠ 1728 := fun h => hsep (h.symm ▸ h1)
  obtain ⟨C,a,b,ha,hb,hw,hid,he⟩ :=
    root_model ho (iterateFrobenius K p r) (fun _ => rfl) hk E hj hz hz'
  let w := a^3-b^2
  change 1728*a^3 = j₀*w at hid
  change w ≠ 0 at hw
  have hder := congrArg D hid
  rw [hD.map_mul,hD.map_mul,h1] at hder
  have hW : w*D (a^3)-a^3*D w ≠ 0 := by
    intro h
    apply mul_ne_zero hsep (pow_ne_zero 2 hw)
    linear_combination -w*hder + D w*hid + 1728*h
  have heq : (a^(p^r))^3-(b^(p^r))^2 = w^(p^r) := by
    have h := map_sub (iterateFrobenius K p r) (a^3) (b^2)
    rw [map_pow,map_pow] at h
    exact h.symm
  have hd := short_realizes_divisors F K h12 (pow_ne_zero _ ha) (pow_ne_zero _ hb)
    (pow_ne_zero _ hw) heq
  rw [← he,realizes_change] at hd
  refine ⟨⟨_,_,hd⟩,?_⟩
  intro d f hdf
  obtain ⟨rfl,rfl⟩ := RealizesDivisors.unique F K hdf hd
  obtain ⟨hle,hbad⟩ := power_degree F K hq hco ha hb hw rfl heq
  rw [hbad]
  exact hle.trans (mul_le_mul_of_nonneg_left
    (short_model_sixfold F K D hD hDmap ha hb hw rfl hW) (by positivity))

end FormalDerivative.Szpiro.Insep
