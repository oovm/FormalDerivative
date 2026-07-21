import FormalDerivativeSylvester.FiveLargeRowDerivative

set_option maxHeartbeats 12800000

/-!
# 大点行导数的次数预算

对正指数 `A`，定义其在 `T'` 中强制的最小幂次代价
`cost A = if Even A then A else A-1`。四个互异素位的幂乘积整除 `T'`，
而 `deg T'<deg T=3δ`，所以 `∑ cost A_i<3`。

本文件先记录只涉及指数的算术推论：
* 若 `e=2`，则四个最小行全部命中 `T`，每个 `A_i≥1`，总次数十二；
  结合 `2a_i=B_i+A_i`、`B_i≤3`，得 `∑ cost A_i≥8`，矛盾。
* 若 `e=1` 且 `∑ A_i=6`，则次数预算只允许 `(3,1,1,1)` 的一个排列。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

/-- 正指数在导数中的幂次代价。 -/
def largeDerivativeCost (a : ℕ) : ℕ := if Even a then a else a - 1

theorem largeDerivativeCost_zero : largeDerivativeCost 0 = 0 := by decide
theorem largeDerivativeCost_one : largeDerivativeCost 1 = 0 := by decide
theorem largeDerivativeCost_two : largeDerivativeCost 2 = 2 := by decide
theorem largeDerivativeCost_three : largeDerivativeCost 3 = 2 := by decide

private theorem four_pow_mul_dvd_of_pairwise_coprime
    {A B C D Z : F2Poly}
    (hAB : IsCoprime A B) (hAC : IsCoprime A C) (hAD : IsCoprime A D)
    (hBC : IsCoprime B C) (hBD : IsCoprime B D) (hCD : IsCoprime C D)
    (ha : A ∣ Z) (hb : B ∣ Z) (hc : C ∣ Z) (hd : D ∣ Z) :
    A * B * C * D ∣ Z := by
  have hBCdvd : B * C ∣ Z := hBC.mul_dvd hb hc
  have hABCop : IsCoprime A (B * C) := hAB.mul_right hAC
  have hABCdvd : A * (B * C) ∣ Z := hABCop.mul_dvd ha hBCdvd
  have hABCDcop : IsCoprime (A * (B * C)) D :=
    hAD.mul_left (hBD.mul_left hCD)
  have hfinal : A * (B * C) * D ∣ Z := hABCDcop.mul_dvd hABCdvd hd
  simpa [mul_assoc] using hfinal

/-- 次数预算给出 `sum cost < 3`。 -/
theorem large_row_cost_sum_lt_three
    {P Q R S T : F2Poly} {e a5 b5 c5 d5 : ℕ}
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hR : Irreducible R) (hRM : R.Monic)
    (hS : Irreducible S) (hSM : S.Monic)
    (hT : Irreducible T) (hTM : T.Monic)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hPS : P ≠ S)
    (hQR : Q ≠ R) (hQS : Q ≠ S) (hRS : R ≠ S)
    (hPT : P ≠ T) (hQT : Q ≠ T) (hRT : R ≠ T) (hST : S ≠ T)
    (he0 : 0 < e) (ha0 : 0 < a5) (hb0 : 0 < b5) (hc0 : 0 < c5) (hd0 : 0 < d5)
    (hmD : T.natDegree = 3 * P.natDegree)
    (hQdeg : Q.natDegree = P.natDegree)
    (hRdeg : R.natDegree = P.natDegree)
    (hSdeg : S.natDegree = P.natDegree)
    (hEqT : geomSum T (2 * e) = P ^ a5 * Q ^ b5 * R ^ c5 * S ^ d5) :
    largeDerivativeCost a5 + largeDerivativeCost b5 +
      largeDerivativeCost c5 + largeDerivativeCost d5 < 3 := by
  have hδ : 0 < P.natDegree := natDegree_pos_of_monic_irreducible hP hPM
  have hEqP : geomSum T (2 * e) = P ^ a5 * (Q ^ b5 * R ^ c5 * S ^ d5) := by
    rw [hEqT]; ring
  have hEqQ : geomSum T (2 * e) = Q ^ b5 * (P ^ a5 * R ^ c5 * S ^ d5) := by
    rw [hEqT]; ring
  have hEqR : geomSum T (2 * e) = R ^ c5 * (P ^ a5 * Q ^ b5 * S ^ d5) := by
    rw [hEqT]; ring
  have hEqS : geomSum T (2 * e) = S ^ d5 * (P ^ a5 * Q ^ b5 * R ^ c5) := by
    rw [hEqT]; ring
  have haDvd : P ^ largeDerivativeCost a5 ∣ derivative T := by
    by_cases ha : Even a5
    · simpa [largeDerivativeCost, ha] using
        large_row_even_exponent_pow_dvd_derivative_T
          hT hTM hP hPM (fun h => hPT h.symm) he0 ha0 ha hEqP
    · have ho : Odd a5 := Nat.not_even_iff_odd.mp ha
      simpa [largeDerivativeCost, ha] using
        large_row_odd_exponent_pred_pow_dvd_derivative_T
          hT hTM hP hPM (fun h => hPT h.symm) he0 ha0 hEqP
  have hbDvd : Q ^ largeDerivativeCost b5 ∣ derivative T := by
    by_cases hb : Even b5
    · simpa [largeDerivativeCost, hb] using
        large_row_even_exponent_pow_dvd_derivative_T
          hT hTM hQ hQM (fun h => hQT h.symm) he0 hb0 hb hEqQ
    · simpa [largeDerivativeCost, hb] using
        large_row_odd_exponent_pred_pow_dvd_derivative_T
          hT hTM hQ hQM (fun h => hQT h.symm) he0 hb0 hEqQ
  have hcDvd : R ^ largeDerivativeCost c5 ∣ derivative T := by
    by_cases hc : Even c5
    · simpa [largeDerivativeCost, hc] using
        large_row_even_exponent_pow_dvd_derivative_T
          hT hTM hR hRM (fun h => hRT h.symm) he0 hc0 hc hEqR
    · simpa [largeDerivativeCost, hc] using
        large_row_odd_exponent_pred_pow_dvd_derivative_T
          hT hTM hR hRM (fun h => hRT h.symm) he0 hc0 hEqR
  have hdDvd : S ^ largeDerivativeCost d5 ∣ derivative T := by
    by_cases hd : Even d5
    · simpa [largeDerivativeCost, hd] using
        large_row_even_exponent_pow_dvd_derivative_T
          hT hTM hS hSM (fun h => hST h.symm) he0 hd0 hd hEqS
    · simpa [largeDerivativeCost, hd] using
        large_row_odd_exponent_pred_pow_dvd_derivative_T
          hT hTM hS hSM (fun h => hST h.symm) he0 hd0 hEqS
  have hcopPQ : IsCoprime (P ^ largeDerivativeCost a5) (Q ^ largeDerivativeCost b5) :=
    ((prime_of_irreducible hP).coprime_iff_not_dvd.mpr (by
      intro hdvd
      exact hPQ (eq_of_monic_of_associated hPM hQM
        ((hP.dvd_irreducible_iff_associated hQ).mp hdvd)))).pow
  have hcopPR : IsCoprime (P ^ largeDerivativeCost a5) (R ^ largeDerivativeCost c5) :=
    ((prime_of_irreducible hP).coprime_iff_not_dvd.mpr (by
      intro hdvd
      exact hPR (eq_of_monic_of_associated hPM hRM
        ((hP.dvd_irreducible_iff_associated hR).mp hdvd)))).pow
  have hcopPS : IsCoprime (P ^ largeDerivativeCost a5) (S ^ largeDerivativeCost d5) :=
    ((prime_of_irreducible hP).coprime_iff_not_dvd.mpr (by
      intro hdvd
      exact hPS (eq_of_monic_of_associated hPM hSM
        ((hP.dvd_irreducible_iff_associated hS).mp hdvd)))).pow
  have hcopQR : IsCoprime (Q ^ largeDerivativeCost b5) (R ^ largeDerivativeCost c5) :=
    ((prime_of_irreducible hQ).coprime_iff_not_dvd.mpr (by
      intro hdvd
      exact hQR (eq_of_monic_of_associated hQM hRM
        ((hQ.dvd_irreducible_iff_associated hR).mp hdvd)))).pow
  have hcopQS : IsCoprime (Q ^ largeDerivativeCost b5) (S ^ largeDerivativeCost d5) :=
    ((prime_of_irreducible hQ).coprime_iff_not_dvd.mpr (by
      intro hdvd
      exact hQS (eq_of_monic_of_associated hQM hSM
        ((hQ.dvd_irreducible_iff_associated hS).mp hdvd)))).pow
  have hcopRS : IsCoprime (R ^ largeDerivativeCost c5) (S ^ largeDerivativeCost d5) :=
    ((prime_of_irreducible hR).coprime_iff_not_dvd.mpr (by
      intro hdvd
      exact hRS (eq_of_monic_of_associated hRM hSM
        ((hR.dvd_irreducible_iff_associated hS).mp hdvd)))).pow
  have hprodDvd : P ^ largeDerivativeCost a5 * Q ^ largeDerivativeCost b5 *
      R ^ largeDerivativeCost c5 * S ^ largeDerivativeCost d5 ∣ derivative T :=
    four_pow_mul_dvd_of_pairwise_coprime
      hcopPQ hcopPR hcopPS hcopQR hcopQS hcopRS haDvd hbDvd hcDvd hdDvd
  have hTder0 : derivative T ≠ 0 := derivative_ne_zero_of_irreducible hT
  have hdegLe := natDegree_le_of_dvd hprodDvd hTder0
  have hdegProd : (P ^ largeDerivativeCost a5 * Q ^ largeDerivativeCost b5 *
      R ^ largeDerivativeCost c5 * S ^ largeDerivativeCost d5).natDegree =
      (largeDerivativeCost a5 + largeDerivativeCost b5 +
        largeDerivativeCost c5 + largeDerivativeCost d5) * P.natDegree := by
    have hp0 : P ^ largeDerivativeCost a5 ≠ 0 := pow_ne_zero _ hP.ne_zero
    have hq0 : Q ^ largeDerivativeCost b5 ≠ 0 := pow_ne_zero _ hQ.ne_zero
    have hr0 : R ^ largeDerivativeCost c5 ≠ 0 := pow_ne_zero _ hR.ne_zero
    have hs0 : S ^ largeDerivativeCost d5 ≠ 0 := pow_ne_zero _ hS.ne_zero
    rw [show P ^ largeDerivativeCost a5 * Q ^ largeDerivativeCost b5 *
      R ^ largeDerivativeCost c5 * S ^ largeDerivativeCost d5 =
      P ^ largeDerivativeCost a5 * (Q ^ largeDerivativeCost b5 *
        (R ^ largeDerivativeCost c5 * S ^ largeDerivativeCost d5)) by ring,
      natDegree_mul hp0 (mul_ne_zero hq0 (mul_ne_zero hr0 hs0)),
      natDegree_mul hq0 (mul_ne_zero hr0 hs0), natDegree_mul hr0 hs0,
      natDegree_pow, natDegree_pow, natDegree_pow, natDegree_pow,
      hQdeg, hRdeg, hSdeg]
    ring
  have hTdeg : (derivative T).natDegree < T.natDegree :=
    natDegree_derivative_lt (Nat.ne_of_gt (natDegree_pos_of_monic_irreducible hT hTM))
  rw [hdegProd] at hdegLe
  have hTdeg3 : (derivative T).natDegree < 3 * P.natDegree := hTdeg.trans_eq hmD
  have hlt : (largeDerivativeCost a5 + largeDerivativeCost b5 +
      largeDerivativeCost c5 + largeDerivativeCost d5) * P.natDegree <
      3 * P.natDegree := lt_of_le_of_lt hdegLe hTdeg3
  exact (Nat.mul_lt_mul_right hδ).mp hlt

end

end FormalDerivativeSylvester
