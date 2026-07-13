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

end

end FormalDerivativeSylvester
