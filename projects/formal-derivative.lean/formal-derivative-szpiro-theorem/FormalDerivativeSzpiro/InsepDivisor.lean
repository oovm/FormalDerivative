import FormalDerivativeSzpiro.InsepOrder

/-! Frobenius comparison on the finite and inverse charts together. -/
namespace FormalDerivative.Szpiro.Insep
open WeierstrassCurve
open scoped Polynomial RatFunc nonZeroDivisors IntermediateField.algebraAdjoinAdjoin
open Polynomial FunctionField

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

variable {u v w : K} {q : ℕ}

theorem power_place (hq : 0 < q) (hp : IsCoprime (12:ℤ) (q:ℤ))
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (he : u^3-v^2 = w)
    (heq : (u^q)^3-(v^q)^2 = w^q) (P : Place F K) :
    shortDiscriminant F K (u^q) (v^q) (w^q) P ≤
      (q:ℤ) * shortDiscriminant F K u v w P ∧
    shortBadDivisor F K (u^q) (v^q) (w^q) P = shortBadDivisor F K u v w P := by
  have hq' : 0 < (q:ℤ) := by exact_mod_cast hq
  have hm : mordellMin F K (u^q) (v^q) (w^q) P = (q:ℤ)*mordellMin F K u v w P := by
    rw [mordellMin_apply F K (pow_ne_zero _ hu) (pow_ne_zero _ hv) (pow_ne_zero _ hw) heq,
      mordellMin_apply F K hu hv hw he,trueDivisorFinsupp_pow F K hu,
      trueDivisorFinsupp_pow F K hv]
    simp only [Finsupp.smul_apply,nsmul_eq_mul]
    rw [mul_left_comm (3:ℤ) (q:ℤ),mul_left_comm (2:ℤ) (q:ℤ),mul_min_of_nonneg _ _ hq'.le]
  have hmc : mordellMin F K u v w P ≤ trueDivisorFinsupp F K w P := by
    rw [mordellMin,divisorMin_mordell_apply F K hu hv hw he]
    exact trueDivisor_w_ge_min F K hu hv hw he P
  have h := local_power _ _ _ hq' hp hmc
  simp only [shortBadDivisor,Finsupp.add_apply,divisorRadical_apply,shortDiscriminant,
    shortCommon,modelScale,Finsupp.mapRange_apply,Finsupp.sub_apply,Finsupp.smul_apply,
    nsmul_eq_mul,Nat.cast_ofNat,hm,trueDivisorFinsupp_pow F K hw]
  exact ⟨h.1,h.2.1⟩

theorem power_degree (hq : 0 < q) (hp : IsCoprime (12:ℤ) (q:ℤ))
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (he : u^3-v^2 = w)
    (heq : (u^q)^3-(v^q)^2 = w^q) :
    fullDivisorDegree F K (shortDiscriminant F K (u^q) (v^q) (w^q)) ≤
      (q:ℤ)*fullDivisorDegree F K (shortDiscriminant F K u v w) ∧
    shortBadDivisor F K (u^q) (v^q) (w^q) = shortBadDivisor F K u v w := by
  have h := power_place F K hq hp hu hv hw he heq
  refine ⟨?_,Finsupp.ext fun P => (h P).2⟩
  rw [← fullDivisorDegree_nsmul]
  apply fullDivisorDegree_le_of_apply_le F K
  intro P
  simpa only [Finsupp.smul_apply,nsmul_eq_mul] using (h P).1

end FormalDerivative.Szpiro.Insep
