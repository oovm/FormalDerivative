import FormalDerivativeRiemann.ProjectionPointBound
import FormalDerivativeRiemann.EulerSubtower

/-!
# 把实际点数的双侧界送入一般 Euler 零点定理
-/

namespace FormalDerivativeRiemann.GeneralFunctionField

open FunctionField FormalDerivative Finset PowerSeries
open scoped Polynomial RatFunc Classical

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

variable (F K : Type*) [Field F] [Fintype F] [DecidableEq F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

variable {F K} {P : Place F K} {a b : ℤ} {x y : K} {m : ℕ}

variable (F)

/-- 实际 Euler 对数导数在所有充分大的偶数层满足平方根界。 -/
theorem exists_eulerB_even_error (hfull : FullConstantField F K) :
    ∃ C M : ℕ, ∀ n : ℕ, M ≤ n → 1 ≤ n →
      ‖eulerB F K (2*n) - ((Fintype.card F : ℂ) ^ (2*n) + 1)‖ ≤
        (C : ℝ) * (Real.sqrt (Fintype.card F : ℝ)) ^ (2*n) := by
  obtain ⟨C, M, h⟩ := exists_square_point_error F hfull
  refine ⟨C, M, ?_⟩
  intro n hn hn1
  have hq : Fintype.card F ^ (2*n) = (Fintype.card F ^ n)^2 := by
    rw [Nat.mul_comm, pow_mul]
  have hm : M ≤ Fintype.card F ^ n :=
    hn.trans (Nat.le_of_lt (Nat.lt_pow_self Fintype.one_lt_card))
  have he := h _ _ (by omega : 0 < 2*n) hm hq
  let N := ∑ d ∈ (2*n).divisors, d * placeCount F K d
  have hcast : eulerB F K (2*n) - ((Fintype.card F : ℂ) ^ (2*n) + 1) =
      (( (N : ℝ) - (((Fintype.card F ^ n : ℕ) : ℝ)^2 + 1) : ℝ) : ℂ) := by
    have hh := congrArg (Nat.cast : ℕ → ℂ) hq
    push_cast at hh
    simp only [eulerB, N, hh]
    push_cast
    rfl
  rw [hcast, Complex.norm_real, Real.norm_eq_abs, pow_mul, Real.sq_sqrt (by positivity)]
  simpa only [Nat.cast_pow] using he

/-- 此处只留下实际 ζ 分子的代数条件，不再要求点数界或逆根模长。 -/
theorem eulerZeta_norm_of_numerator (hfull : FullConstantField F K)
    {s : Multiset ℂ} {g : ℕ} (hzero : ∀ c ∈ s, c ≠ 0)
    (hdeg : (eulerNumeratorPoly s).natDegree = 2 * g)
    (hlead : ‖(eulerNumeratorPoly s).leadingCoeff‖ = (Fintype.card F : ℝ) ^ g)
    (hZeta : placeZetaSer F K =
      eulerNumerator s * geomOne * geomGeom (Fintype.card F : ℂ)) :
    ∀ c ∈ s, ‖c‖ = Real.sqrt (Fintype.card F : ℝ) := by
  obtain ⟨C, M, h⟩ := exists_eulerB_even_error F hfull
  exact eulerZeta_norm_of_subtower (d := 2) (N := M) (A := (C : ℝ)) (by decide)
    (by positivity) hzero hdeg hlead hZeta h

end FormalDerivativeRiemann.GeneralFunctionField
