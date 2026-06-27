import FormalDerivativeSylvester.MinimalDegreePrimes

/-!
# 恰有四个互异素因子的标准数据

四因子排除定理的入口只关心规范因子表的 `toFinset`。本文件把该基数为四的
候选展开成四个互异的首一不可约因子，并记录每个因子都整除 `F`、其重数为正且为偶数。
-/

namespace FormalDerivativeSylvester

open Polynomial UniqueFactorizationMonoid Multiset

noncomputable section

variable {F : F2Poly}

/-- 规范因子表的互异支撑。 -/
noncomputable def primeSupport (F : F2Poly) : Finset F2Poly :=
  (normalizedFactors F).toFinset

theorem mem_primeSupport {P : F2Poly} :
    P ∈ primeSupport F ↔ P ∈ normalizedFactors F := by
  simp [primeSupport]

/-- 从四支撑集合得到四个互异的首一不可约因子。 -/
theorem exists_four_primes_of_card_primeSupport_eq_four
    (hF0 : F ≠ 0) (hcard : (primeSupport F).card = 4) :
    ∃ P Q R S : F2Poly,
      P ≠ Q ∧ P ≠ R ∧ P ≠ S ∧ Q ≠ R ∧ Q ≠ S ∧ R ≠ S ∧
      P.Monic ∧ Q.Monic ∧ R.Monic ∧ S.Monic ∧
      Irreducible P ∧ Irreducible Q ∧ Irreducible R ∧ Irreducible S ∧
      P ∣ F ∧ Q ∣ F ∧ R ∣ F ∧ S ∣ F ∧
      ∀ X ∈ normalizedFactors F, X = P ∨ X = Q ∨ X = R ∨ X = S := by
  classical
  have hcard' : (primeSupport F).card = 4 := hcard
  rw [Finset.card_eq_four] at hcard'
  obtain ⟨P, Q, R, S, hPQ, hPR, hPS, hQR, hQS, hRS, hset⟩ := hcard'
  have hmem : ∀ X, X ∈ primeSupport F ↔ X = P ∨ X = Q ∨ X = R ∨ X = S := by
    intro X
    rw [hset]
    simp
  have hspec : ∀ X ∈ primeSupport F,
      X.Monic ∧ Irreducible X ∧ X ∣ F := by
    intro X hX
    have hnorm := (Polynomial.mem_normalizedFactors_iff hF0).mp (mem_primeSupport.mp hX)
    exact ⟨hnorm.2.1, hnorm.1, hnorm.2.2⟩
  obtain ⟨hPM, hPirr, hPdvd⟩ := hspec P ((hmem P).mpr (Or.inl rfl))
  obtain ⟨hQM, hQirr, hQdvd⟩ := hspec Q ((hmem Q).mpr (Or.inr (Or.inl rfl)))
  obtain ⟨hRM, hRirr, hRdvd⟩ := hspec R ((hmem R).mpr (Or.inr (Or.inr (Or.inl rfl))))
  obtain ⟨hSM, hSirr, hSdvd⟩ := hspec S ((hmem S).mpr (Or.inr (Or.inr (Or.inr rfl))))
  refine ⟨P, Q, R, S, hPQ, hPR, hPS, hQR, hQS, hRS,
    hPM, hQM, hRM, hSM, hPirr, hQirr, hRirr, hSirr,
    hPdvd, hQdvd, hRdvd, hSdvd, ?_⟩
  intro X hX
  exact (hmem X).mp (mem_primeSupport.mpr hX)

/-- 四个互异成员且支撑基数为四时，支撑恰为这四个点。 -/
theorem primeSupport_eq_of_card_four_and_mem
    {P Q R S : F2Poly} (hcard : (primeSupport F).card = 4)
    (hP : P ∈ primeSupport F) (hQ : Q ∈ primeSupport F)
    (hR : R ∈ primeSupport F) (hS : S ∈ primeSupport F)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hPS : P ≠ S)
    (hQR : Q ≠ R) (hQS : Q ≠ S) (hRS : R ≠ S) :
    primeSupport F = {P, Q, R, S} := by
  have hsub : ({P, Q, R, S} : Finset F2Poly) ⊆ primeSupport F := by
    intro X hX
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl | rfl | rfl <;> assumption
  have hcardInsert : ({P, Q, R, S} : Finset F2Poly).card = 4 := by
    simp [hPQ, hPR, hPS, hQR, hQS, hRS]
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

/-- 奇条件排除 `X` 与 `X+1` 的整除；每个支撑素因子的次数严格大于一。 -/
theorem one_lt_natDegree_of_oddPerfect_prime
    (hF0 : F ≠ 0) (hPerfect : OddPerfectPolynomial F hF0)
    {P : F2Poly} (hPmem : P ∈ normalizedFactors F) : 1 < P.natDegree := by
  have hPM : P.Monic := (Polynomial.mem_normalizedFactors_iff hF0).mp hPmem |>.2.1
  have hPirr : Irreducible P := (Polynomial.mem_normalizedFactors_iff hF0).mp hPmem |>.1
  have hPdvd : P ∣ F := dvd_of_mem_normalizedFactors hPmem
  have hpos : 0 < P.natDegree := by
    by_contra h
    have hP0 : P.natDegree = 0 := by omega
    have hP1 : P = 1 := hPM.natDegree_eq_zero.mp hP0
    exact hPirr.not_isUnit (hP1 ▸ isUnit_one)
  by_contra hnot
  have hdeg1 : P.natDegree = 1 := by omega
  have hPab : P = X + C (P.coeff 0) := hPM.eq_X_add_C hdeg1
  let b : ZMod 2 := P.coeff 0
  have hb : b = 0 ∨ b = 1 := by
    have hv := b.val_lt
    have hbval : b.val = 0 ∨ b.val = 1 := by omega
    rcases hbval with hb0 | hb1
    · left
      rw [← ZMod.natCast_zmod_val b, hb0]
      rfl
    · right
      rw [← ZMod.natCast_zmod_val b, hb1]
      rfl
  rcases hb with hb0 | hb1
  · have hc0 : P.coeff 0 = 0 := by exact_mod_cast hb0
    have hP0 : P = X := by rw [hPab, hc0, C_0, add_zero]
    have hPX : (X : F2Poly) ∣ F := hP0 ▸ hPdvd
    exact hPerfect.odd.1 hPX
  · have hc1 : P.coeff 0 = 1 := by exact_mod_cast hb1
    have hP1 : P = X + 1 := by rw [hPab, hc1, C_1]
    have hPX1 : (X + 1 : F2Poly) ∣ F := hP1 ▸ hPdvd
    exact hPerfect.odd.2 hPX1

/-- 奇完全候选的每个支撑素数的重数是正偶数，故可写成 `2*(a+1)`。 -/
theorem exists_positive_even_exponent
    (hF0 : F ≠ 0) (hPerfect : OddPerfectPolynomial F hF0)
    {P : F2Poly} (hPmem : P ∈ normalizedFactors F) :
    ∃ n : ℕ, multiplicity P F = 2 * (n + 1) := by
  have hP : Irreducible P := (Polynomial.mem_normalizedFactors_iff hF0).mp hPmem |>.1
  have hfinite : FiniteMultiplicity P F :=
    FiniteMultiplicity.of_not_isUnit (prime_of_irreducible hP).not_isUnit hF0
  have hpos : 0 < multiplicity P F :=
    multiplicity_pos_of_dvd (dvd_of_mem_normalizedFactors hPmem) hfinite
  have heven := oddPerfect_multiplicity_even hPerfect hP
  obtain ⟨k, hk⟩ := heven
  have hkpos : 0 < k := by omega
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hkpos)
  exact ⟨n, by omega⟩

end

end FormalDerivativeSylvester
