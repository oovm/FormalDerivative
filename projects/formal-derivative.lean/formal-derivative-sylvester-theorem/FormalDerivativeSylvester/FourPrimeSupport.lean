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
