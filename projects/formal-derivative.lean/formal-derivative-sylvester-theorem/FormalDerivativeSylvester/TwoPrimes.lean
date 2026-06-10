import FormalDerivativeSylvester.LocalFactors
import Mathlib.Data.Multiset.Count

/-!
# 两个素因子的除数参数化

固定互异首一不可约 `P,Q` 与 `F=P^aQ^b`。每个首一因子 `D` 的规范因子表都是
`replicate i P + replicate j Q`，其中 `i≤a`、`j≤b`。
-/

namespace FormalDerivativeSylvester

open Polynomial UniqueFactorizationMonoid Multiset

noncomputable section

variable {P Q : F2Poly}

/-- 两素因子幂的规范因子表。 -/
theorem normalizedFactors_two_pow (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic) (a b : ℕ) :
    normalizedFactors (P ^ a * Q ^ b) = replicate a P + replicate b Q := by
  have hP0 : P ≠ 0 := hP.ne_zero
  have hQ0 : Q ≠ 0 := hQ.ne_zero
  rw [normalizedFactors_mul (pow_ne_zero a hP0) (pow_ne_zero b hQ0),
    normalizedFactors_pow, normalizedFactors_pow,
    normalizedFactors_irreducible hP, normalizedFactors_irreducible hQ,
    hPM.normalize_eq_self, hQM.normalize_eq_self, Multiset.nsmul_singleton,
    Multiset.nsmul_singleton]

/-- 两素因子幂在 `P` 处的重数为 `a`。 -/
theorem multiplicity_P_two_pow (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic) (hPQ : P ≠ Q) (a b : ℕ) :
    multiplicity P (P ^ a * Q ^ b) = a := by
  rw [multiplicity_eq_count_normalizedFactors hP]
  simp only [hPM.normalize_eq_self]
  rw [normalizedFactors_two_pow hP hPM hQ hQM, count_add, count_replicate_self, count_replicate]
  have hQP : Q ≠ P := fun h => hPQ h.symm
  simp [hPQ, hQP]

/-- 两素因子幂在 `Q` 处的重数为 `b`。 -/
theorem multiplicity_Q_two_pow (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic) (hPQ : P ≠ Q) (a b : ℕ) :
    multiplicity Q (P ^ a * Q ^ b) = b := by
  rw [multiplicity_eq_count_normalizedFactors hQ]
  simp only [hQM.normalize_eq_self]
  rw [normalizedFactors_two_pow hP hPM hQ hQM, count_add, count_replicate, count_replicate_self]
  have hQP : Q ≠ P := fun h => hPQ h.symm
  have hPQ' : P ≠ Q := hPQ
  simp [hQP, hPQ']

/-- 其他不可约 `R` 不出现于两素因子幂。 -/
theorem multiplicity_other_two_pow (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic) {R : F2Poly} (hR : Irreducible R)
    (hRM : R.Monic) (hRP : R ≠ P) (hRQ : R ≠ Q) (a b : ℕ) :
    multiplicity R (P ^ a * Q ^ b) = 0 := by
  rw [multiplicity_eq_count_normalizedFactors hR]
  simp only [hRM.normalize_eq_self]
  rw [normalizedFactors_two_pow hP hPM hQ hQM, count_add, count_replicate, count_replicate]
  have hPR : P ≠ R := fun h => hRP h.symm
  have hQR : Q ≠ R := fun h => hRQ h.symm
  simp [hPR, hQR]

section Divisors

variable {a b i j : ℕ}

/-- 指数对对应的多项式 `P^i Q^j`。 -/
def twoPrimeDivisor (P Q : F2Poly) (ij : ℕ × ℕ) : F2Poly :=
  P ^ ij.1 * Q ^ ij.2

/-- 若 `D∣P^aQ^b`，其规范表由两个受界 replicate 组成。 -/
theorem normalizedFactors_of_monic_dvd_two_pow (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic) (hPQ : P ≠ Q) {D : F2Poly}
    (hDM : D.Monic) (hD0 : D ≠ 0) (hDvd : D ∣ P ^ a * Q ^ b) :
    ∃ i j, i ≤ a ∧ j ≤ b ∧
      normalizedFactors D = replicate i P + replicate j Q := by
  have hF0 : P ^ a * Q ^ b ≠ 0 :=
    mul_ne_zero (pow_ne_zero a hP.ne_zero) (pow_ne_zero b hQ.ne_zero)
  have hle : normalizedFactors D ≤ normalizedFactors (P ^ a * Q ^ b) :=
    (dvd_iff_normalizedFactors_le_normalizedFactors hD0 hF0).mp hDvd
  rw [normalizedFactors_two_pow hP hPM hQ hQM] at hle
  let i := count P (normalizedFactors D)
  let j := count Q (normalizedFactors D)
  have hi : i ≤ a := by
    have hc := Multiset.le_iff_count.mp hle P
    have hQP : Q ≠ P := fun h => hPQ h.symm
    simpa [i, count_add, count_replicate_self, count_replicate, hPQ, hQP] using hc
  have hj : j ≤ b := by
    have hc := Multiset.le_iff_count.mp hle Q
    have hQP : Q ≠ P := fun h => hPQ h.symm
    simpa [j, count_add, count_replicate, count_replicate_self, hQP, hPQ] using hc
  refine ⟨i, j, hi, hj, ?_⟩
  apply Multiset.ext.mpr
  intro R
  by_cases hRP : R = P
  · subst R
    have hQP : Q ≠ P := fun h => hPQ h.symm
    simp [i, j, count_add, count_replicate_self, count_replicate, hPQ, hQP]
  · by_cases hRQ : R = Q
    · subst R
      have hQP : Q ≠ P := fun h => hPQ h.symm
      simp [i, j, count_add, count_replicate, count_replicate_self, hPQ, hQP]
    · have hRnotP : R ∉ normalizedFactors D := by
        intro hmem
        have hRmemF : R ∈ replicate a P + replicate b Q := Multiset.mem_of_le hle hmem
        rw [mem_add, mem_replicate, mem_replicate] at hRmemF
        rcases hRmemF with hR | hR
        · exact hRP hR.2
        · exact hRQ hR.2
      rw [count_eq_zero.mpr hRnotP]
      have hPR : P ≠ R := fun h => hRP h.symm
      have hQR : Q ≠ R := fun h => hRQ h.symm
      simp [count_add, count_replicate, hPR, hQR]

/-- 从两素因子规范表恢复 `P` 的指数。 -/
theorem count_P_replicate_two (hPQ : P ≠ Q) (i j : ℕ) :
    count P (replicate i P + replicate j Q) = i := by
  have hQP : Q ≠ P := fun h => hPQ h.symm
  simp [count_add, count_replicate_self, count_replicate, hPQ, hQP]

/-- 从两素因子规范表恢复 `Q` 的指数。 -/
theorem count_Q_replicate_two (hPQ : P ≠ Q) (i j : ℕ) :
    count Q (replicate i P + replicate j Q) = j := by
  have hQP : Q ≠ P := fun h => hPQ h.symm
  simp [count_add, count_replicate_self, count_replicate, hPQ, hQP]

/-- 首一 `D` 的规范表唯一决定 `D=P^iQ^j`。 -/
theorem eq_twoPrimeDivisor_of_normalizedFactors (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic) (hPQ : P ≠ Q) {D : F2Poly}
    (hDM : D.Monic) (hrep : normalizedFactors D = replicate i P + replicate j Q) :
    D = twoPrimeDivisor P Q (i, j) := by
  have hD0 : D ≠ 0 := hDM.ne_zero
  have hlead := leadingCoeff_mul_prod_normalizedFactors D
  rw [hDM.leadingCoeff, C_1, one_mul, hrep, prod_add, prod_replicate,
    prod_replicate] at hlead
  exact hlead.symm

/-- 每个首一因子等于某个受界 `P^iQ^j`。 -/
theorem exists_eq_twoPrimeDivisor_of_monic_dvd (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic) (hPQ : P ≠ Q) {D : F2Poly}
    (hDM : D.Monic) (hDvd : D ∣ P ^ a * Q ^ b) :
    ∃ i j, i ≤ a ∧ j ≤ b ∧ D = twoPrimeDivisor P Q (i, j) := by
  have hD0 : D ≠ 0 := hDM.ne_zero
  obtain ⟨i, j, hi, hj, hrep⟩ :=
    normalizedFactors_of_monic_dvd_two_pow hP hPM hQ hQM hPQ hDM hD0 hDvd
  exact ⟨i, j, hi, hj, eq_twoPrimeDivisor_of_normalizedFactors hP hPM hQ hQM hPQ hDM hrep⟩

/-- 所有受界指数对都给出首一因子。 -/
theorem twoPrimeDivisor_monic_dvd (hPM : P.Monic) (hQM : Q.Monic)
    (i j : ℕ) (hi : i ≤ a) (hj : j ≤ b) :
    (twoPrimeDivisor P Q (i, j)).Monic ∧
      twoPrimeDivisor P Q (i, j) ∣ P ^ a * Q ^ b := by
  constructor
  · exact (Polynomial.Monic.pow hPM i).mul (Polynomial.Monic.pow hQM j)
  · have hPdiv : P ^ i ∣ P ^ a := pow_dvd_pow P hi
    have hQdiv : Q ^ j ∣ Q ^ b := pow_dvd_pow Q hj
    exact mul_dvd_mul hPdiv hQdiv

end Divisors

/-- **两素因子的除数和乘积公式。** -/
theorem monicDivisorSum_two_pow (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic) (hPQ : P ≠ Q)
    (a b : ℕ) (hF : P ^ a * Q ^ b ≠ 0) :
    monicDivisorSum (P ^ a * Q ^ b) hF = geomSum P a * geomSum Q b := by
  classical
  let F := P ^ a * Q ^ b
  letI := monicDivisorFintype F hF
  let S : Finset (ℕ × ℕ) := Finset.range (a + 1) ×ˢ Finset.range (b + 1)
  let ip : MonicDivisor F → ℕ := fun D => multiplicity P D.1
  let jq : MonicDivisor F → ℕ := fun D => multiplicity Q D.1
  have hrep (D : MonicDivisor F) : ∃ i j, i ≤ a ∧ j ≤ b ∧
      normalizedFactors D.1 = replicate i P + replicate j Q :=
    normalizedFactors_of_monic_dvd_two_pow hP hPM hQ hQM hPQ
      D.2.1 D.2.1.ne_zero D.2.2
  have hip (D : MonicDivisor F) : ip D ≤ a := by
    obtain ⟨i, j, hi, _, hrep⟩ := hrep D
    have hcount := congrArg (count P) hrep
    rw [count_P_replicate_two hPQ] at hcount
    have hmult : multiplicity P D.1 = count P (normalizedFactors D.1) := by
      rw [multiplicity_eq_count_normalizedFactors hP]
      simp only [hPM.normalize_eq_self]
    change multiplicity P D.1 ≤ a
    rw [hmult, hcount]
    exact hi
  have hjq (D : MonicDivisor F) : jq D ≤ b := by
    obtain ⟨i, j, _, hj, hrep⟩ := hrep D
    have hcount := congrArg (count Q) hrep
    rw [count_Q_replicate_two hPQ] at hcount
    have hmult : multiplicity Q D.1 = count Q (normalizedFactors D.1) := by
      rw [multiplicity_eq_count_normalizedFactors hQ]
      simp only [hQM.normalize_eq_self]
    change multiplicity Q D.1 ≤ b
    rw [hmult, hcount]
    exact hj
  have hDval (D : MonicDivisor F) : D.1 = twoPrimeDivisor P Q (ip D, jq D) := by
    obtain ⟨i, j, _, _, hrep⟩ := hrep D
    have hcountP := congrArg (count P) hrep
    have hcountQ := congrArg (count Q) hrep
    rw [count_P_replicate_two hPQ] at hcountP
    rw [count_Q_replicate_two hPQ] at hcountQ
    have hi : ip D = i := by
      change multiplicity P D.1 = i
      rw [multiplicity_eq_count_normalizedFactors hP]
      simp only [hPM.normalize_eq_self]
      exact hcountP
    have hj : jq D = j := by
      change multiplicity Q D.1 = j
      rw [multiplicity_eq_count_normalizedFactors hQ]
      simp only [hQM.normalize_eq_self]
      exact hcountQ
    rw [hi, hj]
    exact eq_twoPrimeDivisor_of_normalizedFactors hP hPM hQ hQM hPQ D.2.1 hrep
  have hpair (D : MonicDivisor F) : (ip D, jq D) ∈ S := by
    simp only [S, Finset.mem_product, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (hip D), Nat.lt_succ_of_le (hjq D)⟩
  have hinj : Function.Injective fun D : MonicDivisor F => (ip D, jq D) := by
    intro D E hEq
    apply Subtype.ext
    rw [hDval D, hDval E]
    exact congrArg (fun x : ℕ × ℕ => twoPrimeDivisor P Q x) hEq
  have hsurj : ∀ x ∈ S, ∃ D : MonicDivisor F, (ip D, jq D) = x := by
    rintro ⟨u, v⟩ hx
    have hu : u ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hx).1)
    have hv : v ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hx).2)
    have hmem := twoPrimeDivisor_monic_dvd hPM hQM u v hu hv
    let D : MonicDivisor F := ⟨twoPrimeDivisor P Q (u, v), hmem⟩
    have hipu : ip D = u := multiplicity_P_two_pow hP hPM hQ hQM hPQ u v
    have jqv : jq D = v := multiplicity_Q_two_pow hP hPM hQ hQM hPQ u v
    exact ⟨D, Prod.ext hipu jqv⟩
  calc
    monicDivisorSum F hF = ∑ D : MonicDivisor F, twoPrimeDivisor P Q (ip D, jq D) := by
      unfold monicDivisorSum
      apply Finset.sum_congr rfl
      intro D _
      exact hDval D
    _ = ∑ x ∈ S, twoPrimeDivisor P Q x := by
      apply Finset.sum_bij (fun D _ => (ip D, jq D))
      · intro D _
        exact hpair D
      · intro D _ E _ hEq
        exact hinj hEq
      · intro b hb
        obtain ⟨D, hD⟩ := hsurj b hb
        exact ⟨D, Finset.mem_univ D, hD⟩
      · intro D _
        rfl
    _ = geomSum P a * geomSum Q b := by
      change ∑ x ∈ Finset.range (a + 1) ×ˢ Finset.range (b + 1),
        P ^ x.1 * Q ^ x.2 = _
      rw [Finset.sum_product]
      rw [← Finset.sum_mul_sum]
      rfl

end

end FormalDerivativeSylvester
