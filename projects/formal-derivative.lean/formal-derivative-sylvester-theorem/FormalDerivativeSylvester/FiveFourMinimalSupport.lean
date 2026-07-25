import FormalDerivativeSylvester.FiveFourMinimalClosed
import FormalDerivativeSylvester.FiveSupportAssembly

/-!
# 四最小度五支撑的支持集级排除

给定 `primeSupport F={P,Q,R,S,T}`，其中 `P,Q,R,S` 同度且严格小于 `T`，
直接装配五素幂局部系统并调用 `no_four_minimal_local_system`。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

/-- 四最小度五支撑的奇完全多项式不存在。 -/
theorem no_four_minimal_five_support_oddPerfect
    {F P Q R S T : F2Poly} (hF0 : F ≠ 0)
    (hPerfect : OddPerfectPolynomial F hF0)
    (hsupport : primeSupport F = {P, Q, R, S, T})
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hPS : P ≠ S) (hPT : P ≠ T)
    (hQR : Q ≠ R) (hQS : Q ≠ S) (hQT : Q ≠ T)
    (hRS : R ≠ S) (hRT : R ≠ T) (hST : S ≠ T)
    (hPQdeg : P.natDegree = Q.natDegree)
    (hPRdeg : P.natDegree = R.natDegree)
    (hPSdeg : P.natDegree = S.natDegree)
    (hPTlt : P.natDegree < T.natDegree) : False := by
  have hPmem : P ∈ primeSupport F := by rw [hsupport]; simp
  have hQmem : Q ∈ primeSupport F := by rw [hsupport]; simp
  have hRmem : R ∈ primeSupport F := by rw [hsupport]; simp
  have hSmem : S ∈ primeSupport F := by rw [hsupport]; simp
  have hTmem : T ∈ primeSupport F := by rw [hsupport]; simp
  obtain ⟨hP, hPM, _⟩ := prime_data_of_mem_primeSupport hF0 hPmem
  obtain ⟨hQ, hQM, _⟩ := prime_data_of_mem_primeSupport hF0 hQmem
  obtain ⟨hR, hRM, _⟩ := prime_data_of_mem_primeSupport hF0 hRmem
  obtain ⟨hS, hSM, _⟩ := prime_data_of_mem_primeSupport hF0 hSmem
  obtain ⟨hT, hTM, _⟩ := prime_data_of_mem_primeSupport hF0 hTmem
  obtain ⟨a, b, c, d, e, b1, c1, d1, e1, a2, c2, d2, e2,
    a3, b3, d3, e3, a4, b4, c4, e4, a5, b5, c5, d5,
    ha0, hb0, hc0, hd0, he0, hP0, hQ0, hR0, hS0,
    hEqP, hEqQ, hEqR, hEqS, hEqT,
    hconsP, hconsQ, hconsR, hconsS, hconsT,
    hdegP, hdegQ, hdegR, hdegS, hdegT⟩ :=
    exists_five_support_local_system hF0 hPerfect
      hP hPM hQ hQM hR hRM hS hSM hT hTM
      hPQ hPR hPS hPT hQR hQS hQT hRS hRT hST hsupport
  exact no_four_minimal_local_system
    hP hPM hQ hQM hR hRM hS hSM hT hTM
    hPQ hPR hPS hPT hQR hQS hQT hRS hRT hST
    hP0 hQ0 hR0 hS0 hPQdeg hPRdeg hPSdeg hPTlt
    ha0 hb0 hc0 hd0 he0 hconsP hconsQ hconsR hconsS hconsT
    hEqP hEqQ hEqR hEqS hEqT hdegP hdegQ hdegR hdegS hdegT

end

end FormalDerivativeSylvester
