import FormalDerivativeSylvester.CaseThreeDerivativeGaps
import FormalDerivativeSylvester.Lemma24Applications
import FormalDerivativeSylvester.ModPContradictions

set_option maxHeartbeats 6400000

/-!
# Case 3A13a 的公共化简

`b1=0, a2=1, c2=0`，故 `σ(P^{2a})=R^{c1}S^{d1}`。
文献 3A 与次数顺序迫使 `c1=1,d1=0`，于是 `E1: σ(P^{2a})=R`。
Lemma 2.4 再给出 `a3=0`。本文件先记录这些公共事实及 `c=1` 前的次数消元；
`a=1` 的最终模 `P` 矛盾由 `ModPContradictions` 提供。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

variable {P Q R S : F2Poly} {a b c d : ℕ}
variable {hF : P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c) * S ^ (2 * d)) ≠ 0}
variable {c1 d1 d2 a3 b3 a4 b4 c4 : ℕ}

/-- 3A13a 的 `E1=R` 标准化及 `a3=0`。 -/
theorem case3A13a_normalize
    (hPerfect : OddPerfectPolynomial
      (P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c) * S ^ (2 * d))) hF)
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hR : Irreducible R) (hRM : R.Monic)
    (hS : Irreducible S) (hSM : S.Monic)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hPS : P ≠ S)
    (hQR : Q ≠ R) (hQS : Q ≠ S) (hRS : R ≠ S)
    (hPQdeg : P.natDegree = Q.natDegree)
    (hPRlt : P.natDegree < R.natDegree)
    (hRSlt : R.natDegree < S.natDegree)
    (ha0 : 0 < a) (hb0 : 0 < b) (hc0 : 0 < c) (hd0 : 0 < d)
    (hE1 : geomSum P (2 * a) = R ^ c1 * S ^ d1)
    (hE2 : geomSum Q (2 * b) = P * S ^ d2)
    (hE3 : geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S)
    (hE4 : geomSum S (2 * d) = P ^ a4 * Q ^ b4 * R ^ c4)
    (hc1 : c1 = 1) (hd1 : d1 = 0) (hd2 : d2 = 1) :
    geomSum P (2 * a) = R ∧ a3 = 0 ∧ d = 1 := by
  have hEqP : geomSum P (2 * a) = Q ^ 0 * R ^ c1 * S ^ d1 := by simpa using hE1
  have hEqQ : geomSum Q (2 * b) = P ^ 1 * R ^ 0 * S ^ d2 := by simpa using hE2
  have hEqR : geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S ^ 1 := by simpa using hE3
  obtain ⟨hd, _hsum, _hd1le, _hd2le, _hd3⟩ := case3_d_eq_one
    hPerfect hP hPM hQ hQM hR hRM hS hSM
    hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt ha0 hb0 hc0 hd0 hEqP hEqQ hEqR
  have hE1R : geomSum P (2 * a) = R := by
    rw [hE1, hc1, hd1]
    simp
  have ha3zero := a3_eq_zero_of_geomSum_P_eq_R hP ha0 hE1R hEqR
  exact ⟨hE1R, ha3zero, hd⟩

end

end FormalDerivativeSylvester
