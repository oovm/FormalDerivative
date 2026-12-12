import FormalDerivativeSzpiro.InsepGenerator

/-! The degree over a nonconstant parameter strictly decreases at every
Frobenius extraction, so the formal derivative eventually detects it. -/
namespace FormalDerivative.Szpiro.Insep
open Polynomial IntermediateField
open scoped Polynomial IntermediateField
open scoped RatFunc

theorem strict_power {F K : Type*} [Field F] [Field K] [Algebra F K]
    (p : ℕ) [CharP F p] {y : K} (hy : Transcendental F y) :
    F⟮y^p⟯ < F⟮y⟯ := by
  refine lt_of_le_not_ge (adjoin_simple_le_iff.mpr
    (pow_mem (mem_adjoin_simple_self F y) p)) ?_
  intro h
  obtain ⟨r,s,he⟩ := (mem_adjoin_simple_iff F y).mp (adjoin_simple_le_iff.mp h)
  have hs : aeval (y^p) s ≠ 0 := by
    intro hz
    exact hy.ne_zero (he.trans (by rw [hz,div_zero]))
  have hi : X * s.comp (X^p) = r.comp (X^p) := by
    apply transcendental_iff_injective.mp hy
    rw [map_mul,aeval_X,aeval_comp,aeval_comp,map_pow,aeval_X]
    exact (eq_div_iff hs).mp he
  have hd := congrArg derivative hi
  rw [derivative_mul,derivative_X,derivative_comp,derivative_comp,derivative_X_pow,
    CharP.cast_eq_zero F p,map_zero,zero_mul,zero_mul,zero_mul,mul_zero,add_zero,one_mul] at hd
  apply hs
  simpa only [aeval_comp,map_pow,aeval_X,map_zero] using congrArg (aeval y) hd

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]
  (p : ℕ) [Fact p.Prime] [CharP F p] [CharP K p] [PerfectRing F p]

theorem extract_root (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    {y : K} (hy : Transcendental F y) :
    ∃ (r : ℕ) (z : K), y = z^(p^r) ∧ Transcendental F z ∧ D z ≠ 0 := by
  generalize he : Module.finrank F⟮y⟯ K = n
  induction n using Nat.strong_induction_on generalizing y with
  | ind n ih =>
    by_cases h : D y = 0
    · obtain ⟨w,rfl⟩ := (function_kernel F K p D hD hDmap y).mp h
      have hw : Transcendental F w := fun ha => hy (ha.pow p)
      letI := FunctionField.finiteDimensional_of_adjoin_transcendental hy
      have hlt := finrank_lt_of_gt (strict_power p hw)
      rw [he] at hlt
      obtain ⟨r,z,hz,ht,hd⟩ := ih _ hlt hw rfl
      exact ⟨r+1,z,by rw [hz,pow_succ,pow_mul],ht,hd⟩
    · exact ⟨0,y,by rw [pow_zero,pow_one],hy,h⟩

end FormalDerivative.Szpiro.Insep
