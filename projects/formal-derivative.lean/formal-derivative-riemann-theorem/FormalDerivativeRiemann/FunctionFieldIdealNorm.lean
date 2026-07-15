import FormalDerivativeRiemann.FunctionFieldPlaceFiniteness
import FormalDerivative.Algebra.FunctionFieldIdealQuotientDegree
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.FieldTheory.Finiteness

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 800000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 有限位置的绝对范数

对非零理想 `I ⊆ O_K`，商 `O_K/I` 有限，且

`Ideal.absNorm I = q ^ Module.finrank F (O_K ⧸ I)`.

特别地，位置 `Q` 的范数为 `q ^ deg Q`，素理想幂 `Q^e` 的范数为
`q^(e deg Q)`。这给出一般 Euler 乘积局部因子所需的范数接口。
-/

namespace FormalDerivativeRiemann
namespace GeneralFunctionField

open Polynomial IsDedekindDomain FormalDerivative FunctionField
open scoped Polynomial RatFunc nonZeroDivisors

variable (F K : Type*) [Field F] [Fintype F] [DecidableEq F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

/-- 非零理想的绝对范数等于剩余商的基数。 -/
theorem absNorm_eq_natCard_quotient (I : Ideal (ringOfIntegers F K)) (hI : I ≠ ⊥) :
    Ideal.absNorm I = Nat.card (ringOfIntegers F K ⧸ I) := by
  rw [Ideal.absNorm_of_ne_bot hI, Submodule.cardQuot_apply]

/-- 商基数等于 `q` 的 `F`-维数次幂。 -/
theorem natCard_quotient_eq_q_pow_finrank (I : Ideal (ringOfIntegers F K)) (hI : I ≠ ⊥) :
    Nat.card (ringOfIntegers F K ⧸ I) =
      Fintype.card F ^ Module.finrank F (ringOfIntegers F K ⧸ I) := by
  haveI : Module.Finite F (ringOfIntegers F K ⧸ I) :=
    idealQuotient_finiteDimensional F K I hI
  rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card]

/-- 非零理想的绝对范数等于 `q ^ finrank_F`。 -/
theorem absNorm_eq_q_pow_finrank (I : Ideal (ringOfIntegers F K)) (hI : I ≠ ⊥) :
    Ideal.absNorm I = Fintype.card F ^ Module.finrank F (ringOfIntegers F K ⧸ I) := by
  rw [absNorm_eq_natCard_quotient F K I hI, natCard_quotient_eq_q_pow_finrank F K I hI]

/-- 位置范数 `N Q = q^(deg Q)`。 -/
theorem absNorm_place (Q : FinitePlace F K) :
    Ideal.absNorm Q.asIdeal = Fintype.card F ^ placeDegree F K Q := by
  rw [absNorm_eq_q_pow_finrank F K Q.asIdeal Q.ne_bot]
  rfl

/-- 素位置幂的范数 `N(Q^e) = q^(e deg Q)`。 -/
theorem absNorm_place_pow (Q : FinitePlace F K) (e : ℕ) :
    Ideal.absNorm (Q.asIdeal ^ e) = Fintype.card F ^ (e * placeDegree F K Q) := by
  have hpow : Q.asIdeal ^ e ≠ ⊥ := pow_ne_zero e Q.ne_bot
  have hprime : Q.asIdeal.IsPrime := Q.isPrime
  rw [absNorm_eq_q_pow_finrank F K (Q.asIdeal ^ e) hpow,
    finrank_quotient_primePow F K Q.asIdeal Q.ne_bot e]
  rfl

end GeneralFunctionField
end FormalDerivativeRiemann
