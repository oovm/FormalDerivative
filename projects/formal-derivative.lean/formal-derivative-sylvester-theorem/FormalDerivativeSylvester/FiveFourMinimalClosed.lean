import FormalDerivativeSylvester.FiveMThreeClosed
import FormalDerivativeSylvester.FiveMTwoClosed
import FormalDerivativeSylvester.FiveMinimalInternalRows

set_option maxHeartbeats 12800000

/-!
# 五支撑中四最小点配置的完整排除

四个最小行都不命中唯一大点时，八个内部命中必然产生一对同度互除。
否则命中分类给出 `m≥2` 与 `deg T=mδ`，而大点行的导数间隙迫使 `m=2` 或 `3`。
这两种情形分别由 `no_m_two_four_minimal_local_system` 和
`no_m_three_four_minimal_local_system` 排除。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

/-- 四最小点配置的全部局部 Euler 系统均不可能成立。 -/
theorem no_four_minimal_local_system
    {P Q R S T : F2Poly}
    {a b c d e b1 c1 d1 e1 a2 c2 d2 e2 a3 b3 d3 e3
      a4 b4 c4 e4 a5 b5 c5 d5 : ℕ}
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hR : Irreducible R) (hRM : R.Monic)
    (hS : Irreducible S) (hSM : S.Monic)
    (hT : Irreducible T) (hTM : T.Monic)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hPS : P ≠ S) (hPT : P ≠ T)
    (hQR : Q ≠ R) (hQS : Q ≠ S) (hQT : Q ≠ T)
    (hRS : R ≠ S) (hRT : R ≠ T) (hST : S ≠ T)
    (hP0 : eval 0 P = 1) (hQ0 : eval 0 Q = 1)
    (hR0 : eval 0 R = 1) (hS0 : eval 0 S = 1)
    (hPQdeg : P.natDegree = Q.natDegree)
    (hPRdeg : P.natDegree = R.natDegree)
    (hPSdeg : P.natDegree = S.natDegree)
    (hPTlt : P.natDegree < T.natDegree)
    (ha0 : 0 < a) (hb0 : 0 < b) (hc0 : 0 < c) (hd0 : 0 < d) (he0 : 0 < e)
    (hconsP : 2 * a = a2 + a3 + a4 + a5)
    (hconsQ : 2 * b = b1 + b3 + b4 + b5)
    (hconsR : 2 * c = c1 + c2 + c4 + c5)
    (hconsS : 2 * d = d1 + d2 + d3 + d5)
    (hconsT : 2 * e = e1 + e2 + e3 + e4)
    (hEqP : geomSum P (2 * a) = Q ^ b1 * R ^ c1 * S ^ d1 * T ^ e1)
    (hEqQ : geomSum Q (2 * b) = P ^ a2 * R ^ c2 * S ^ d2 * T ^ e2)
    (hEqR : geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S ^ d3 * T ^ e3)
    (hEqS : geomSum S (2 * d) = P ^ a4 * Q ^ b4 * R ^ c4 * T ^ e4)
    (hEqT : geomSum T (2 * e) = P ^ a5 * Q ^ b5 * R ^ c5 * S ^ d5)
    (hdegP : 2 * a * P.natDegree =
      b1 * Q.natDegree + c1 * R.natDegree + d1 * S.natDegree + e1 * T.natDegree)
    (hdegQ : 2 * b * Q.natDegree =
      a2 * P.natDegree + c2 * R.natDegree + d2 * S.natDegree + e2 * T.natDegree)
    (hdegR : 2 * c * R.natDegree =
      a3 * P.natDegree + b3 * Q.natDegree + d3 * S.natDegree + e3 * T.natDegree)
    (hdegS : 2 * d * S.natDegree =
      a4 * P.natDegree + b4 * Q.natDegree + c4 * R.natDegree + e4 * T.natDegree)
    (hdegT : 2 * e * T.natDegree =
      a5 * P.natDegree + b5 * Q.natDegree + c5 * R.natDegree + d5 * S.natDegree) :
    False := by
  by_cases hzero : e1 = 0 ∧ e2 = 0 ∧ e3 = 0 ∧ e4 = 0
  · exact no_four_minimal_internal_local_rows
      hP hPM hQ hQM hR hRM hS hSM hT hTM
      hPQ hPR hPS hPT hQR hQS hQT hRS hRT hST
      hPQdeg hPRdeg hPSdeg hPTlt ha0 hb0 hc0 hd0
      hzero.1 hzero.2.1 hzero.2.2.1 hzero.2.2.2
      hEqP hEqQ hEqR hEqS hdegP hdegQ hdegR hdegS
  · have hclass := four_minimal_large_hit_classification
      hP hPM hQ hQM hR hRM hS hSM hT hTM
      hPQ hPR hPS hPT hQR hQS hQT hRS hRT hST
      hPQdeg hPRdeg hPSdeg hPTlt ha0 hb0 hc0 hd0 he0 hconsT
      hEqP hEqQ hEqR hEqS hdegP hdegQ hdegR hdegS
    obtain ⟨_he12, _he1, _he2, _he3, _he4, m, hm2, hmD, _hnP, _hnQ, _hnR, _hnS⟩ :=
      hclass
    have hder := large_row_derivative_sum_lt
      hT hTM he0 hP.ne_zero hQ.ne_zero hR.ne_zero hS.ne_zero
      hPQdeg.symm hPRdeg.symm hPSdeg.symm hEqT
    have hm23 := large_row_m_eq_two_or_three
      hP hPM he0 hm2 hmD hdegT hPQdeg.symm hPRdeg.symm hPSdeg.symm hder
    rcases hm23 with hmTwo | hmThree
    · have hmD2 : T.natDegree = 2 * P.natDegree := by
        rw [hmD, hmTwo]
      exact no_m_two_four_minimal_local_system
        hP hPM hQ hQM hR hRM hS hSM hT hTM
        hPQ hPR hPS hPT hQR hQS hQT hRS hRT hST
        hP0 hQ0 hR0 hS0 hPQdeg hPRdeg hPSdeg
        ha0 hb0 hc0 hd0 he0 hconsP hconsQ hconsR hconsS hconsT
        hEqP hEqQ hEqR hEqS hEqT hdegP hdegQ hdegR hdegS hdegT hmD2
    · have hmD3 : T.natDegree = 3 * P.natDegree := by
        rw [hmD, hmThree]
      exact no_m_three_four_minimal_local_system
        hP hPM hQ hQM hR hRM hS hSM hT hTM
        hPQ hPR hPS hPT hQR hQS hQT hRS hRT hST
        hP0 hQ0 hR0 hS0 hPQdeg hPRdeg hPSdeg
        ha0 hb0 hc0 hd0 he0 hconsP hconsQ hconsR hconsS hconsT
        hEqP hEqQ hEqR hEqS hEqT hdegP hdegQ hdegR hdegS hdegT hmD3

end

end FormalDerivativeSylvester
