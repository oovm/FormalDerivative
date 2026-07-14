import FormalDerivativeSylvester.FiveMinimalLargeRow

set_option maxHeartbeats 6400000

/-!
# `deg T=2deg P` 时的大次数位行

平方因子次数界迫使大点行的四个指数至多一；次数总和为 `4e`，故 `e=1`，
且四个指数都等于一。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

/-- 大次数位行的四个指数之和。 -/
theorem large_row_exponent_sum_eq
    {P Q R S T : F2Poly} {e m a5 b5 c5 d5 : ℕ}
    (hP : Irreducible P) (hPM : P.Monic)
    (hmD : T.natDegree = m * P.natDegree)
    (hdegT : 2 * e * T.natDegree =
      a5 * P.natDegree + b5 * Q.natDegree + c5 * R.natDegree + d5 * S.natDegree)
    (hQdeg : Q.natDegree = P.natDegree)
    (hRdeg : R.natDegree = P.natDegree)
    (hSdeg : S.natDegree = P.natDegree) :
    a5 + b5 + c5 + d5 = 2 * e * m := by
  have hδ : 0 < P.natDegree := natDegree_pos_of_monic_irreducible hP hPM
  rw [hQdeg, hRdeg, hSdeg] at hdegT
  have hdegT' : 2 * e * T.natDegree =
      (a5 + b5 + c5 + d5) * P.natDegree := by
    calc
      2 * e * T.natDegree =
          a5 * P.natDegree + b5 * P.natDegree + c5 * P.natDegree + d5 * P.natDegree := hdegT
      _ = (a5 + b5 + c5 + d5) * P.natDegree := by ring
  rw [hmD, show 2 * e * (m * P.natDegree) = (2 * e * m) * P.natDegree by ring] at hdegT'
  exact (Nat.mul_right_cancel hδ hdegT').symm

/-- 当 `deg T=2deg P` 时，大次数位行的所有指数至多一。 -/
theorem large_row_exponents_le_one_of_m_two
    {P Q R S T : F2Poly} {e a5 b5 c5 d5 : ℕ}
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hR : Irreducible R) (hRM : R.Monic)
    (hS : Irreducible S) (hSM : S.Monic)
    (hT : Irreducible T) (hTM : T.Monic)
    (hTP : T ≠ P) (hTQ : T ≠ Q) (hTR : T ≠ R) (hTS : T ≠ S)
    (he0 : 0 < e)
    (hmD : T.natDegree = 2 * P.natDegree)
    (hQdeg : Q.natDegree = P.natDegree)
    (hRdeg : R.natDegree = P.natDegree)
    (hSdeg : S.natDegree = P.natDegree)
    (hEqT : geomSum T (2 * e) = P ^ a5 * Q ^ b5 * R ^ c5 * S ^ d5) :
    a5 ≤ 1 ∧ b5 ≤ 1 ∧ c5 ≤ 1 ∧ d5 ≤ 1 := by
  have hQ2 : 2 * Q.natDegree = T.natDegree := by omega
  have hR2 : 2 * R.natDegree = T.natDegree := by omega
  have hS2 : 2 * S.natDegree = T.natDegree := by omega
  have hEqP : geomSum T (2 * e) =
      P ^ a5 * (Q ^ b5 * R ^ c5 * S ^ d5) := by
    rw [hEqT]
    ring
  have ha : a5 ≤ 1 := by
    by_contra hnot
    have hn : 1 < a5 := by omega
    have hlt := natDegree_gt_two_of_pow_mul_eq_geomSum_two_mul
      hT hTM hP hPM hTP he0 hn hEqP
    rw [hmD] at hlt
    omega
  have hEqQ : geomSum T (2 * e) =
      Q ^ b5 * (P ^ a5 * R ^ c5 * S ^ d5) := by
    rw [hEqT]
    ring
  have hb : b5 ≤ 1 := by
    by_contra hnot
    have hn : 1 < b5 := by omega
    have hlt := natDegree_gt_two_of_pow_mul_eq_geomSum_two_mul
      hT hTM hQ hQM hTQ he0 hn hEqQ
    rw [hQ2] at hlt
    omega
  have hEqR : geomSum T (2 * e) =
      R ^ c5 * (P ^ a5 * Q ^ b5 * S ^ d5) := by
    rw [hEqT]
    ring
  have hc : c5 ≤ 1 := by
    by_contra hnot
    have hn : 1 < c5 := by omega
    have hlt := natDegree_gt_two_of_pow_mul_eq_geomSum_two_mul
      hT hTM hR hRM hTR he0 hn hEqR
    rw [hR2] at hlt
    omega
  have hEqS : geomSum T (2 * e) =
      S ^ d5 * (P ^ a5 * Q ^ b5 * R ^ c5) := by
    rw [hEqT]
    ring
  have hd : d5 ≤ 1 := by
    by_contra hnot
    have hn : 1 < d5 := by omega
    have hlt := natDegree_gt_two_of_pow_mul_eq_geomSum_two_mul
      hT hTM hS hSM hTS he0 hn hEqS
    rw [hS2] at hlt
    omega
  exact ⟨ha, hb, hc, hd⟩

/-- `m=2` 时必有 `e=1`，且大次数位行恰为四个一次最小素幂的乘积。 -/
theorem m_two_large_row_forces_e_one
    {P Q R S T : F2Poly} {e a5 b5 c5 d5 : ℕ}
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hR : Irreducible R) (hRM : R.Monic)
    (hS : Irreducible S) (hSM : S.Monic)
    (hT : Irreducible T) (hTM : T.Monic)
    (hTP : T ≠ P) (hTQ : T ≠ Q) (hTR : T ≠ R) (hTS : T ≠ S)
    (he0 : 0 < e)
    (hmD : T.natDegree = 2 * P.natDegree)
    (hQdeg : Q.natDegree = P.natDegree)
    (hRdeg : R.natDegree = P.natDegree)
    (hSdeg : S.natDegree = P.natDegree)
    (hdegT : 2 * e * T.natDegree =
      a5 * P.natDegree + b5 * Q.natDegree + c5 * R.natDegree + d5 * S.natDegree)
    (hEqT : geomSum T (2 * e) = P ^ a5 * Q ^ b5 * R ^ c5 * S ^ d5) :
    e = 1 ∧ a5 = 1 ∧ b5 = 1 ∧ c5 = 1 ∧ d5 = 1 := by
  have hbounds := large_row_exponents_le_one_of_m_two
    hP hPM hQ hQM hR hRM hS hSM hT hTM hTP hTQ hTR hTS
    he0 hmD hQdeg hRdeg hSdeg hEqT
  have hsum := large_row_exponent_sum_eq hP hPM hmD hdegT hQdeg hRdeg hSdeg
  have hsum' : a5 + b5 + c5 + d5 = 4 * e := by omega
  obtain ⟨ha, hb, hc, hd⟩ := hbounds
  have he1 : e = 1 := by omega
  subst e
  exact ⟨rfl, by omega, by omega, by omega, by omega⟩

end

end FormalDerivativeSylvester
