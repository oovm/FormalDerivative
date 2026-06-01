import FormalDerivative
import Mathlib.RingTheory.DedekindDomain.Factorization

/-!
# 素理想重数的 Euler 导子

在整数系数的理想幺半群代数上，对每个非零素理想 `P` 取
`w_P(I) = v_P(I)`，则 `D_P[I] = v_P(I)[I]`。非零理想的重数满足
`v_P(IJ) = v_P(I) + v_P(J)`，所以 `D_P` 在这些基向量上满足 Leibniz 律。

整数系数是必要的：即使剩余特征为二，算子也不会把重数二误读为零。
二阶算子 `D_P^2 - D_P` 在 `[I]` 上的系数为 `e(e-1)`，恰好只在 `e ≥ 2` 时非零。
-/

namespace FormalDerivativeElementary

open FormalDerivative IsDedekindDomain HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- 素理想 `P` 在理想 `I` 上的整数权重。零理想不参与有限分解，其 `multiplicity`
按 mathlib 的非有限情形约定为零；需要乘法可加性的定理另行假设 `I,J ≠ ⊥`。 -/
noncomputable def primeIdealWeight (v : HeightOneSpectrum R) (I : Ideal R) : ℤ :=
  (multiplicity v.asIdeal I : ℤ)

/-- 理想幺半群代数上的逐素位 Euler 导子。 -/
noncomputable def primeIdealDerivation (v : HeightOneSpectrum R) :
    FormalDerivative.WeightedEnd ℤ (Ideal R) :=
  FormalDerivative.weightedDerivation (primeIdealWeight v)

/-- 二阶重数检测算子 `D_P² - D_P`。 -/
noncomputable def primeIdealSquarefreeOperator (v : HeightOneSpectrum R) :
    FormalDerivative.WeightedEnd ℤ (Ideal R) :=
  primeIdealDerivation v ^ 2 - primeIdealDerivation v

@[simp]
theorem primeIdealDerivation_single (v : HeightOneSpectrum R)
    (I : Ideal R) (r : ℤ) :
    primeIdealDerivation v (MonoidAlgebra.single I r) =
      MonoidAlgebra.single I (r * primeIdealWeight v I) := by
  exact FormalDerivative.weightedDerivation_single (primeIdealWeight v) I r

/-- 非零理想的素位重数在乘法上相加。 -/
theorem primeIdealWeight_mul (v : HeightOneSpectrum R)
    {I J : Ideal R} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    primeIdealWeight v (I * J) = primeIdealWeight v I + primeIdealWeight v J := by
  have hIJ : I * J ≠ ⊥ := mul_ne_zero hI hJ
  have hfin := FiniteMultiplicity.of_prime_left v.prime hIJ
  unfold primeIdealWeight
  exact_mod_cast multiplicity_mul v.prime hfin

/-- `D_P` 在两个非零理想基向量的乘积上满足 Leibniz 律。 -/
theorem primeIdealDerivation_mul_single (v : HeightOneSpectrum R)
    {I J : Ideal R} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    primeIdealDerivation v
        (MonoidAlgebra.single I (1 : ℤ) * MonoidAlgebra.single J 1) =
      primeIdealDerivation v (MonoidAlgebra.single I 1) * MonoidAlgebra.single J 1 +
        MonoidAlgebra.single I 1 * primeIdealDerivation v (MonoidAlgebra.single J 1) := by
  rw [MonoidAlgebra.single_mul_single, primeIdealDerivation_single,
    primeIdealWeight_mul v hI hJ, primeIdealDerivation_single,
    primeIdealDerivation_single, MonoidAlgebra.single_mul_single,
    MonoidAlgebra.single_mul_single]
  simp only [one_mul, mul_one]
  exact MonoidAlgebra.single_add (I * J)
    (primeIdealWeight v I) (primeIdealWeight v J)

/-- 二阶算子在单个理想上的读数为 `e(e-1)`。 -/
theorem primeIdealSquarefreeOperator_single (v : HeightOneSpectrum R)
    (I : Ideal R) :
    primeIdealSquarefreeOperator v (MonoidAlgebra.single I (1 : ℤ)) =
      MonoidAlgebra.single I
        (primeIdealWeight v I * (primeIdealWeight v I - 1)) := by
  have hD2 : (primeIdealDerivation v ^ 2) (MonoidAlgebra.single I (1 : ℤ)) =
      MonoidAlgebra.single I (primeIdealWeight v I ^ 2) := by
    rw [pow_two, Module.End.mul_apply, primeIdealDerivation_single,
      primeIdealDerivation_single]
    simp [pow_two]
  rw [primeIdealSquarefreeOperator, LinearMap.sub_apply, hD2,
    primeIdealDerivation_single]
  simp only [one_mul]
  have hsub : MonoidAlgebra.single I (primeIdealWeight v I ^ 2) -
      MonoidAlgebra.single I (primeIdealWeight v I) =
      MonoidAlgebra.single I (primeIdealWeight v I ^ 2 - primeIdealWeight v I) := by
    exact (MonoidAlgebra.single_sub I
      (primeIdealWeight v I ^ 2) (primeIdealWeight v I)).symm
  rw [hsub]
  exact congrArg (MonoidAlgebra.single I) (by ring)

/-- 重数为零或一时，二阶检测读数为零。 -/
@[simp]
theorem primeIdealSquarefreeOperator_single_of_le_one (v : HeightOneSpectrum R)
    (I : Ideal R) (h : multiplicity v.asIdeal I ≤ 1) :
    primeIdealSquarefreeOperator v (MonoidAlgebra.single I (1 : ℤ)) = 0 := by
  rw [primeIdealSquarefreeOperator_single]
  have hweight : primeIdealWeight v I = 0 ∨ primeIdealWeight v I = 1 := by
    have h' : multiplicity v.asIdeal I = 0 ∨ multiplicity v.asIdeal I = 1 := by omega
    rcases h' with h' | h' <;> simp [primeIdealWeight, h']
  rcases hweight with h' | h' <;> simp [h']

end FormalDerivativeElementary
