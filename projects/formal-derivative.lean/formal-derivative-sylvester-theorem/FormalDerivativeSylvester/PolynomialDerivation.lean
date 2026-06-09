import FormalDerivative
import FormalDerivativeSylvester.PerfectPolynomials
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-!
# 多项式素位的 Euler 权导子

在 `𝔽₂[T]` 的乘法幺半群代数上使用**整数系数**。对不可约多项式 `P`，
`w_P(F) = multiplicity P F`，于是 `D_P[F] = v_P(F)[F]`，并满足 Leibniz 律。
这里的 `D_P` 不是普通多项式求导，也不会把特征二中的 `2e` 吞掉。
-/

namespace FormalDerivativeSylvester

open Polynomial UniqueFactorizationMonoid

noncomputable section

/-- 不可约多项式给出素元。 -/
theorem prime_of_irreducible {P : F2Poly} (hP : Irreducible P) : Prime P :=
  (UniqueFactorizationMonoid.irreducible_iff_prime).mp hP

/-- 非零多项式的素位重数在乘法上相加。 -/
theorem polynomialMultiplicity_mul (P : F2Poly) (hP : Irreducible P)
    {A B : F2Poly} (hA : A ≠ 0) (hB : B ≠ 0) :
    multiplicity P (A * B) = multiplicity P A + multiplicity P B := by
  exact multiplicity_mul (prime_of_irreducible hP)
    (FiniteMultiplicity.of_not_isUnit (prime_of_irreducible hP).not_isUnit
      (mul_ne_zero hA hB))

/-- 多项式素位的整数权重。 -/
noncomputable def polynomialPrimeWeight (P : F2Poly) (F : F2Poly) : ℤ :=
  (multiplicity P F : ℤ)

/-- 乘法幺半群代数上的 Euler 权导子。 -/
noncomputable def polynomialPrimeDerivation (P : F2Poly) :
    FormalDerivative.WeightedEnd ℤ F2Poly :=
  FormalDerivative.weightedDerivation (polynomialPrimeWeight P)

@[simp]
theorem polynomialPrimeDerivation_single (P : F2Poly) (F : F2Poly) (r : ℤ) :
    polynomialPrimeDerivation P (MonoidAlgebra.single F r) =
      MonoidAlgebra.single F (r * polynomialPrimeWeight P F) :=
  FormalDerivative.weightedDerivation_single (polynomialPrimeWeight P) F r

/-- 非零多项式上的权重满足乘法可加性。 -/
theorem polynomialPrimeWeight_mul (P : F2Poly) (hP : Irreducible P)
    {A B : F2Poly} (hA : A ≠ 0) (hB : B ≠ 0) :
    polynomialPrimeWeight P (A * B) =
      polynomialPrimeWeight P A + polynomialPrimeWeight P B := by
  unfold polynomialPrimeWeight
  exact_mod_cast polynomialMultiplicity_mul P hP hA hB

/-- `D_P` 在两个非零多项式基向量的乘积上满足 Leibniz 律。 -/
theorem polynomialPrimeDerivation_mul_single (P : F2Poly) (hP : Irreducible P)
    {A B : F2Poly} (hA : A ≠ 0) (hB : B ≠ 0) :
    polynomialPrimeDerivation P
        (MonoidAlgebra.single A (1 : ℤ) * MonoidAlgebra.single B 1) =
      polynomialPrimeDerivation P (MonoidAlgebra.single A 1) * MonoidAlgebra.single B 1 +
        MonoidAlgebra.single A 1 * polynomialPrimeDerivation P (MonoidAlgebra.single B 1) := by
  rw [MonoidAlgebra.single_mul_single, polynomialPrimeDerivation_single,
    polynomialPrimeWeight_mul P hP hA hB, polynomialPrimeDerivation_single,
    polynomialPrimeDerivation_single, MonoidAlgebra.single_mul_single,
    MonoidAlgebra.single_mul_single]
  simp only [one_mul, mul_one]
  exact MonoidAlgebra.single_add (A * B)
    (polynomialPrimeWeight P A) (polynomialPrimeWeight P B)

/-- 幂的素位读数：`v_P(A^k) = k v_P(A)`。 -/
theorem polynomialMultiplicity_pow (P : F2Poly) (hP : Irreducible P)
    (A : F2Poly) (k : ℕ) :
    multiplicity P (A ^ k) = k * multiplicity P A :=
  multiplicity_pow (prime_of_irreducible hP)

/-- 平方的每个素位重数都是偶数。 -/
theorem even_multiplicity_of_square {P D : F2Poly} (hP : Irreducible P) :
    Even (multiplicity P (D ^ 2)) := by
  rw [polynomialMultiplicity_pow P hP D 2]
  exact ⟨multiplicity P D, by omega⟩

/-- 奇完全多项式的每个不可约因子指数均为偶数。 -/
theorem oddPerfect_multiplicity_even {F : F2Poly} {hF : F ≠ 0}
    (hPerfect : OddPerfectPolynomial F hF) {P : F2Poly} (hP : Irreducible P) :
    Even (multiplicity P F) := by
  obtain ⟨D, _, hsq⟩ := oddPerfect_exists_square_root hPerfect
  rw [hsq]
  exact even_multiplicity_of_square hP

end

end FormalDerivativeSylvester
