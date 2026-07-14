import FormalDerivativeSylvester.FiveLocalSystem

/-!
# 五因子局部行的平方因子上界

若 `X` 的次数不小于源素数 `P`，且 `X ≠ P`，则 `X²` 不整除 `σ(P^{2a})`。
因此当 `σ(P^{2a})` 是四个异于 `P` 的素幂乘积时，每个目标指数至多一。
本文件先记录 P/Q 两个最小度源行的版本。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

/-- 四个目标素位均不小于源次数时，四个指数都至多一。 -/
theorem exponent_le_one_of_geomSum_eq_four_pow_degree_le
    {P Q R S T : F2Poly} {a b1 c1 d1 e1 : ℕ}
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hR : Irreducible R) (hRM : R.Monic)
    (hS : Irreducible S) (hSM : S.Monic)
    (hT : Irreducible T) (hTM : T.Monic)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hPS : P ≠ S) (hPT : P ≠ T)
    (hPQdeg : P.natDegree ≤ Q.natDegree)
    (hPRdeg : P.natDegree ≤ R.natDegree)
    (hPSdeg : P.natDegree ≤ S.natDegree)
    (hPTdeg : P.natDegree ≤ T.natDegree)
    (ha0 : 0 < a)
    (hEq : geomSum P (2 * a) = Q ^ b1 * R ^ c1 * S ^ d1 * T ^ e1) :
    b1 ≤ 1 ∧ c1 ≤ 1 ∧ d1 ≤ 1 ∧ e1 ≤ 1 := by
  have hb : b1 ≤ 1 := by
    by_contra hne
    have hb2 : 2 ≤ b1 := by omega
    have hsq : Q ^ 2 ∣ Q ^ b1 := pow_dvd_pow Q hb2
    have hprod : Q ^ 2 ∣ Q ^ b1 * R ^ c1 * S ^ d1 * T ^ e1 :=
      ((hsq.mul_right _).mul_right _).mul_right _
    rw [← hEq] at hprod
    exact not_square_dvd_geomSum_two_mul_of_natDegree_le
      hP hPM hQ hQM hPQ hPQdeg a ha0 hprod
  have hc : c1 ≤ 1 := by
    by_contra hne
    have hc2 : 2 ≤ c1 := by omega
    have hsq : R ^ 2 ∣ R ^ c1 := pow_dvd_pow R hc2
    have hleft : R ^ 2 ∣ Q ^ b1 * R ^ c1 := hsq.mul_left _
    have hprod : R ^ 2 ∣ Q ^ b1 * R ^ c1 * S ^ d1 * T ^ e1 :=
      (hleft.mul_right _).mul_right _
    rw [← hEq] at hprod
    exact not_square_dvd_geomSum_two_mul_of_natDegree_le
      hP hPM hR hRM hPR hPRdeg a ha0 hprod
  have hd : d1 ≤ 1 := by
    by_contra hne
    have hd2 : 2 ≤ d1 := by omega
    have hsq : S ^ 2 ∣ S ^ d1 := pow_dvd_pow S hd2
    have hR : S ^ 2 ∣ R ^ c1 * S ^ d1 := hsq.mul_left _
    have hQR : S ^ 2 ∣ Q ^ b1 * (R ^ c1 * S ^ d1) := hR.mul_left _
    have hprod : S ^ 2 ∣ Q ^ b1 * R ^ c1 * S ^ d1 * T ^ e1 := by
      simpa [mul_assoc] using hQR.mul_right _
    rw [← hEq] at hprod
    exact not_square_dvd_geomSum_two_mul_of_natDegree_le
      hP hPM hS hSM hPS hPSdeg a ha0 hprod
  have he : e1 ≤ 1 := by
    by_contra hne
    have he2 : 2 ≤ e1 := by omega
    have hsq : T ^ 2 ∣ T ^ e1 := pow_dvd_pow T he2
    have hS : T ^ 2 ∣ S ^ d1 * T ^ e1 := hsq.mul_left _
    have hRS : T ^ 2 ∣ R ^ c1 * (S ^ d1 * T ^ e1) := hS.mul_left _
    have hQRS : T ^ 2 ∣ Q ^ b1 * (R ^ c1 * (S ^ d1 * T ^ e1)) := hRS.mul_left _
    have hprod : T ^ 2 ∣ Q ^ b1 * R ^ c1 * S ^ d1 * T ^ e1 := by
      simpa [mul_assoc] using hQRS
    rw [← hEq] at hprod
    exact not_square_dvd_geomSum_two_mul_of_natDegree_le
      hP hPM hT hTM hPT hPTdeg a ha0 hprod
  exact ⟨hb, hc, hd, he⟩

/-- 两个同度最小素位的 P/Q 行中，八个右侧指数都至多一。 -/
theorem five_P_Q_exponent_bounds
    {P Q R S T : F2Poly} {a b b1 c1 d1 e1 a2 c2 d2 e2 : ℕ}
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hR : Irreducible R) (hRM : R.Monic)
    (hS : Irreducible S) (hSM : S.Monic)
    (hT : Irreducible T) (hTM : T.Monic)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hPS : P ≠ S) (hPT : P ≠ T)
    (hQR : Q ≠ R) (hQS : Q ≠ S) (hQT : Q ≠ T)
    (hPQdeg : P.natDegree = Q.natDegree)
    (hPRlt : P.natDegree < R.natDegree)
    (hPSlt : P.natDegree < S.natDegree)
    (hPTlt : P.natDegree < T.natDegree)
    (ha0 : 0 < a) (hb0 : 0 < b)
    (hEqP : geomSum P (2 * a) = Q ^ b1 * R ^ c1 * S ^ d1 * T ^ e1)
    (hEqQ : geomSum Q (2 * b) = P ^ a2 * R ^ c2 * S ^ d2 * T ^ e2) :
    (b1 ≤ 1 ∧ c1 ≤ 1 ∧ d1 ≤ 1 ∧ e1 ≤ 1) ∧
      (a2 ≤ 1 ∧ c2 ≤ 1 ∧ d2 ≤ 1 ∧ e2 ≤ 1) := by
  have hPbound := exponent_le_one_of_geomSum_eq_four_pow_degree_le
    hP hPM hQ hQM hR hRM hS hSM hT hTM hPQ hPR hPS hPT
    hPQdeg.le hPRlt.le hPSlt.le hPTlt.le ha0 hEqP
  have hQRle : Q.natDegree ≤ R.natDegree := by omega
  have hQSle : Q.natDegree ≤ S.natDegree := by omega
  have hQTle : Q.natDegree ≤ T.natDegree := by omega
  have hQbound := exponent_le_one_of_geomSum_eq_four_pow_degree_le
    hQ hQM hP hPM hR hRM hS hSM hT hTM
    (fun h => hPQ h.symm) hQR hQS hQT
    hPQdeg.symm.le hQRle hQSle hQTle hb0 hEqQ
  exact ⟨hPbound, hQbound⟩

/-- 若最小行在同度素位上的指数至多一，则它必须至少命中一个较大素位。 -/
theorem row_hits_large_of_same_degree
    {X Y Z W V : F2Poly} {a u v w z : ℕ}
    (hX : Irreducible X) (hXM : X.Monic)
    (hXYdeg : X.natDegree = Y.natDegree)
    (ha0 : 0 < a) (hu1 : u ≤ 1)
    (hdeg : 2 * a * X.natDegree =
      u * Y.natDegree + v * Z.natDegree + w * W.natDegree + z * V.natDegree) :
    1 ≤ v + w + z := by
  have hδ : 0 < X.natDegree := natDegree_pos_of_monic_irreducible hX hXM
  by_contra hnot
  have hv0 : v = 0 := by omega
  have hw0 : w = 0 := by omega
  have hz0 : z = 0 := by omega
  rw [hv0, hw0, hz0] at hdeg
  simp only [Nat.zero_mul, add_zero] at hdeg
  have h2a : 2 ≤ 2 * a := by omega
  have hL : 2 * X.natDegree ≤ 2 * a * X.natDegree := by
    simpa using Nat.mul_le_mul_right X.natDegree h2a
  have hR : u * Y.natDegree ≤ X.natDegree := by
    have hu := Nat.mul_le_mul_right Y.natDegree hu1
    rw [hXYdeg]
    simpa using hu
  have hcontra : 2 * X.natDegree ≤ X.natDegree := by
    calc
      2 * X.natDegree ≤ 2 * a * X.natDegree := hL
      _ = u * Y.natDegree := hdeg
      _ ≤ X.natDegree := hR
  omega

end

end FormalDerivativeSylvester
