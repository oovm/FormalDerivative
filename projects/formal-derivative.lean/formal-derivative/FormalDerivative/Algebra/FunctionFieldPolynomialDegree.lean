import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

namespace FormalDerivative

open Polynomial
open UniqueFactorizationMonoid

/-- 多重集的加权和等于按 `toFinset` 聚合的计数加权和。 -/
theorem multiset_sum_map_eq_sum_toFinset_count {α : Type*} [DecidableEq α]
    (s : Multiset α) (g : α → ℕ) :
    (s.map g).sum = ∑ x ∈ s.toFinset, s.count x * g x := by
  rw [Finset.sum_multiset_map_count]
  simp

variable {F : Type*} [Field F] [DecidableEq F]

/-- 多项式次数 = 各首一不可约因子的重数 × 次数 之和。 -/
theorem natDegree_eq_sum_multiplicity_natDegree {f : F[X]} (hf : f ≠ 0) :
    f.natDegree = ∑ p ∈ (normalizedFactors f).toFinset,
      multiplicity (Ideal.span {p}) (Ideal.span {f}) * p.natDegree := by
  calc
    f.natDegree = ((normalizedFactors f).map natDegree).sum :=
      (Polynomial.sum_natDegree_normalizedFactors f).symm
    _ = ∑ p ∈ (normalizedFactors f).toFinset,
          (normalizedFactors f).count p * p.natDegree :=
      multiset_sum_map_eq_sum_toFinset_count _ _
    _ = ∑ p ∈ (normalizedFactors f).toFinset,
          multiplicity (Ideal.span {p}) (Ideal.span {f}) * p.natDegree := by
      refine Finset.sum_congr rfl ?_
      intro p hp
      have hp_mem : p ∈ normalizedFactors f := Multiset.mem_toFinset.mp hp
      have hp_irred : Irreducible p := (prime_of_normalized_factor p hp_mem).irreducible
      have hp_monic : p.Monic := ((Polynomial.mem_normalizedFactors_iff hf).mp hp_mem).2.1
      have hcount : (normalizedFactors f).count p =
          multiplicity (Ideal.span {p}) (Ideal.span {f}) := by
        rw [Ideal.multiplicity_span_eq_multiplicity,
          UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hp_irred,
          hp_monic.normalize_eq_self]
      rw [hcount]

/-- 上述公式的整数版本，供下游使用。 -/
theorem natDegree_eq_sum_multiplicity_natDegree_int {f : F[X]} (hf : f ≠ 0) :
    (f.natDegree : ℤ) = ∑ p ∈ (normalizedFactors f).toFinset,
      (multiplicity (Ideal.span {p}) (Ideal.span {f}) : ℤ) * (p.natDegree : ℤ) := by
  rw [natDegree_eq_sum_multiplicity_natDegree hf]
  push_cast
  rfl

end FormalDerivative
