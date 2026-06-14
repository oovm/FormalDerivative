import FormalDerivativeSylvester.LocalFactors

/-!
# 单个素数幂的首一因子和

`P^a` 的每个首一因子唯一为 `P^i`，其中 `0≤i≤a`，所以
`σ(P^a)=1+P+…+P^a`。
-/

namespace FormalDerivativeSylvester

open Polynomial UniqueFactorizationMonoid Multiset

noncomputable section

variable {P : F2Poly}

/-- 每个首一因子 `D∣P^a` 等于 `P^(multiplicity P D)`。 -/
theorem eq_pow_multiplicity_of_monic_dvd_primePow (hP : Irreducible P) (hPM : P.Monic)
    {a : ℕ} {D : F2Poly} (hDM : D.Monic) (hD0 : D ≠ 0) (hDvd : D ∣ P ^ a) :
    D = P ^ multiplicity P D := by
  have hF0 : P ^ a ≠ 0 := pow_ne_zero a hP.ne_zero
  have hle : normalizedFactors D ≤ normalizedFactors (P ^ a) :=
    (dvd_iff_normalizedFactors_le_normalizedFactors hD0 hF0).mp hDvd
  rw [normalizedFactors_pow, normalizedFactors_irreducible hP,
    hPM.normalize_eq_self] at hle
  have hle' : normalizedFactors D ≤ replicate a P := by
    simpa only [Multiset.nsmul_singleton] using hle
  obtain ⟨i, _, hrep⟩ := Multiset.le_replicate_iff.mp hle'
  have hlead := leadingCoeff_mul_prod_normalizedFactors D
  rw [hDM.leadingCoeff, C_1, one_mul, hrep, Multiset.prod_replicate] at hlead
  have hmult : multiplicity P D = i := by
    rw [multiplicity_eq_count_normalizedFactors hP]
    simp only [hPM.normalize_eq_self, hrep, count_replicate_self]
  rw [hmult]
  exact hlead.symm

/-- `P^a` 的除数和等于局部等比和。 -/
theorem monicDivisorSum_primePow (hP : Irreducible P) (hPM : P.Monic)
    (a : ℕ) (hF : P ^ a ≠ 0) :
    monicDivisorSum (P ^ a) hF = geomSum P a := by
  classical
  letI := monicDivisorFintype (P ^ a) hF
  let S := Finset.range (a + 1)
  let ip : MonicDivisor (P ^ a) → ℕ := fun D => multiplicity P D.1
  have hip (D : MonicDivisor (P ^ a)) : ip D ≤ a := by
    have hD0 : D.1 ≠ 0 := D.2.1.ne_zero
    have hle : normalizedFactors D.1 ≤ normalizedFactors (P ^ a) :=
      (dvd_iff_normalizedFactors_le_normalizedFactors hD0 hF).mp D.2.2
    rw [normalizedFactors_pow, normalizedFactors_irreducible hP,
      hPM.normalize_eq_self] at hle
    have hle' : normalizedFactors D.1 ≤ replicate a P := by
      simpa only [Multiset.nsmul_singleton] using hle
    obtain ⟨i, hi, hrep⟩ := Multiset.le_replicate_iff.mp hle'
    have hmult : ip D = i := by
      change multiplicity P D.1 = i
      rw [multiplicity_eq_count_normalizedFactors hP]
      simp only [hPM.normalize_eq_self, hrep, count_replicate_self]
    omega
  have hDval (D : MonicDivisor (P ^ a)) : D.1 = P ^ ip D :=
    eq_pow_multiplicity_of_monic_dvd_primePow hP hPM D.2.1 D.2.1.ne_zero D.2.2
  have hpair (D : MonicDivisor (P ^ a)) : ip D ∈ S := by
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hip D))
  calc
    monicDivisorSum (P ^ a) hF = ∑ D : MonicDivisor (P ^ a), P ^ ip D := by
      unfold monicDivisorSum
      apply Finset.sum_congr rfl
      intro D _
      exact hDval D
    _ = ∑ i ∈ S, P ^ i := by
      apply Finset.sum_bij (fun D _ => ip D)
      · intro D _
        exact hpair D
      · intro D _ E _ hEq
        apply Subtype.ext
        rw [hDval D, hDval E, hEq]
      · intro i hi
        have hia : i ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hmonic : (P ^ i).Monic := Polynomial.Monic.pow hPM i
        have hdvd : P ^ i ∣ P ^ a := pow_dvd_pow P hia
        let D : MonicDivisor (P ^ a) := ⟨P ^ i, hmonic, hdvd⟩
        refine ⟨D, Finset.mem_univ D, ?_⟩
        exact multiplicity_pow_self_of_prime (prime_of_irreducible hP) i
      · intro D _
        rfl
    _ = geomSum P a := by
      rw [geomSum]

end

end FormalDerivativeSylvester
