import FormalDerivativeSylvester.PolynomialDerivation
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# 单一不可约因子的排除

若 `F = P^a` 且 `a > 0`，则每个非单位因子都被 `P` 整除。
在商 `𝔽₂[T]/(P)` 中，首一因子和只剩 `1`，但完全性要求它等于 `0`。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

variable {P : F2Poly}

private theorem one_mem_monicDivisor (a : ℕ) :
    (1 : F2Poly).Monic ∧ (1 : F2Poly) ∣ P ^ a :=
  ⟨monic_one, one_dvd _⟩

/-- 除 `1` 外，`P^a` 的首一因子都被 `P` 整除。 -/
theorem dvd_of_monicDivisor_pow (hP : Irreducible P) (a : ℕ) (ha : 0 < a)
    (D : F2Poly) (hD : D.Monic) (hDvd : D ∣ P ^ a) (hD1 : D ≠ 1) :
    P ∣ D := by
  by_contra hPD
  have hunit : IsUnit D := by
    have hprime := prime_of_irreducible hP
    have hcoprime : IsCoprime P D := by
      rw [hprime.coprime_iff_not_dvd]
      exact hPD
    have hcopow : IsCoprime (P ^ a) D := hcoprime.pow_left
    exact hcopow.isUnit_of_dvd' hDvd (dvd_refl D)
  exact hD1 (hD.eq_one_of_isUnit hunit)

/-- **单因子排除。** 任意正指数的单个不可约幂都不是奇完全多项式。 -/
theorem no_oddPerfect_primePow (hP : Irreducible P) (a : ℕ) (ha : 0 < a) :
    ¬∃ hF : P ^ a ≠ 0, OddPerfectPolynomial (P ^ a) hF := by
  rintro ⟨hF, hPerfect⟩
  letI := monicDivisorFintype (P ^ a) hF
  let oneD : MonicDivisor (P ^ a) := ⟨1, one_mem_monicDivisor a⟩
  let q := Ideal.span ({P} : Set F2Poly)
  let π : F2Poly →+* F2Poly ⧸ q := Ideal.Quotient.mk q
  have hPzero : π P = 0 := by
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_refl P))
  have hpowzero : π (P ^ a) = 0 := by
    rw [map_pow, hPzero]
    exact zero_pow (Nat.ne_of_gt ha)
  have hterm : ∀ D : MonicDivisor (P ^ a), D ≠ oneD → π D.1 = 0 := by
    intro D hDne
    have hD1 : D.1 ≠ 1 := by
      intro hD1
      apply hDne
      apply Subtype.ext
      exact hD1
    have hPD := dvd_of_monicDivisor_pow hP a ha D.1 D.2.1 D.2.2 hD1
    rcases hPD with ⟨E, hDE⟩
    rw [hDE, map_mul, hPzero, zero_mul]
  have hsum : π (monicDivisorSum (P ^ a) hF) = 1 := by
    unfold monicDivisorSum
    rw [map_sum]
    rw [Finset.sum_eq_single oneD]
    · change π (1 : F2Poly) = 1
      exact map_one π
    · intro D _ hD
      exact hterm D hD
    · intro hnot
      exact (hnot (Finset.mem_univ oneD)).elim
  have hperfect := congrArg π hPerfect.perfect
  rw [hsum, hpowzero] at hperfect
  have h1mem : (1 : F2Poly) ∈ q := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π 1 = 0
    rw [map_one]
    exact hperfect
  have hdiv : P ∣ 1 := Ideal.mem_span_singleton.mp h1mem
  exact hP.not_isUnit (isUnit_of_dvd_one hdiv)

end

end FormalDerivativeSylvester
