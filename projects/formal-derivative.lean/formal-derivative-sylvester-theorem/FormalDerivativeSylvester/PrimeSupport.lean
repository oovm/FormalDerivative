import FormalDerivativeSylvester.OnePrime
import Mathlib.Data.Multiset.Fintype

/-!
# 奇完全多项式至少有两个不同素因子

若规范因子表中任意两项都相等，则它是某个 `P` 的重复表。
首一条件消去首项系数，得到 `F = P ^ a`；非常数性给出 `a > 0`，与单因子排除矛盾。
-/

namespace FormalDerivativeSylvester

open Polynomial UniqueFactorizationMonoid

noncomputable section

variable {F : F2Poly}

/-- 规范因子表至多含一种不可约因子。 -/
def AtMostOnePrimeSupport (F : F2Poly) : Prop :=
  ∀ P ∈ normalizedFactors F, ∀ Q ∈ normalizedFactors F, P = Q

private theorem exists_prime_of_nonconstant_monic (hF0 : F ≠ 0) (hM : F.Monic)
    (hnc : F.natDegree ≠ 0) :
    ∃ P, P ∈ normalizedFactors F := by
  apply exists_mem_normalizedFactors hF0
  intro hunit
  exact hnc (hM.eq_one_of_isUnit hunit |>.symm ▸ natDegree_one)

private theorem primePow_of_atMostOneSupport (hF0 : F ≠ 0) (hM : F.Monic)
    (hnc : F.natDegree ≠ 0) (hone : AtMostOnePrimeSupport F) :
    ∃ (P : F2Poly) (a : ℕ), Irreducible P ∧ 0 < a ∧ F = P ^ a := by
  obtain ⟨P0, hP0⟩ := exists_prime_of_nonconstant_monic hF0 hM hnc
  have hall : ∀ Q ∈ normalizedFactors F, Q = P0 := by
    intro Q hQ
    exact hone Q hQ P0 hP0
  let a := (normalizedFactors F).card
  have hrep : normalizedFactors F = Multiset.replicate a P0 :=
    Multiset.eq_replicate_of_mem hall
  have hirr : Irreducible P0 := irreducible_of_normalized_factor P0 hP0
  have ha : 0 < a := by
    rw [Multiset.card_pos]
    intro hempty
    rw [hempty] at hP0
    exact Multiset.notMem_zero P0 hP0
  have hprod : (normalizedFactors F).prod = P0 ^ a := by
    rw [hrep, Multiset.prod_replicate]
  refine ⟨P0, a, hirr, ha, ?_⟩
  have hlead := leadingCoeff_mul_prod_normalizedFactors F
  rw [hM.leadingCoeff, C_1, one_mul, hprod] at hlead
  exact hlead.symm

/-- **至少两个不同素因子。** 每个奇完全多项式都含两个互异的首一不可约因子。 -/
theorem oddPerfect_exists_two_distinct_primes {hF : F ≠ 0}
    (hPerfect : OddPerfectPolynomial F hF) :
    ∃ P Q : F2Poly,
      Irreducible P ∧ P.Monic ∧ P ∣ F ∧
      Irreducible Q ∧ Q.Monic ∧ Q ∣ F ∧ P ≠ Q := by
  have hnot : ¬AtMostOnePrimeSupport F := by
    intro hone
    obtain ⟨P, a, hP, ha, hFa⟩ :=
      primePow_of_atMostOneSupport hF hPerfect.monic hPerfect.nonconstant hone
    subst F
    exact no_oddPerfect_primePow hP a ha ⟨hF, hPerfect⟩
  have hpush : ∃ P, P ∈ normalizedFactors F ∧ ∃ Q, Q ∈ normalizedFactors F ∧ P ≠ Q := by
    simpa only [AtMostOnePrimeSupport, not_forall, Classical.not_imp, exists_prop,
      not_and] using hnot
  obtain ⟨P, hPmem, Q, hQmem, hPQ⟩ := hpush
  have hPspec := (Polynomial.mem_normalizedFactors_iff hF).mp hPmem
  have hQspec := (Polynomial.mem_normalizedFactors_iff hF).mp hQmem
  exact ⟨P, Q, hPspec.1, hPspec.2.1, hPspec.2.2,
    hQspec.1, hQspec.2.1, hQspec.2.2, hPQ⟩

end

end FormalDerivativeSylvester
