import FormalDerivativeSylvester.FiveLocalSystem
import FormalDerivativeSylvester.FiveSupportRepresentatives
import FormalDerivativeSylvester.ModPContradictions

/-!
# 五支撑奇完全候选的局部系统装配

从 `primeSupport F={P,Q,R,S,T}` 一次性构造正半偶指数、五行局部 Euler 方程、
指数守恒和次数方程。各分支仍可只接收自己需要的方程，不依赖支持集或分解过程。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

/-- 五支撑支持集给出的完整局部数据。 -/
theorem exists_five_support_local_system
    {F P Q R S T : F2Poly}
    (hF0 : F ≠ 0) (hPerfect : OddPerfectPolynomial F hF0)
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hR : Irreducible R) (hRM : R.Monic)
    (hS : Irreducible S) (hSM : S.Monic)
    (hT : Irreducible T) (hTM : T.Monic)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hPS : P ≠ S) (hPT : P ≠ T)
    (hQR : Q ≠ R) (hQS : Q ≠ S) (hQT : Q ≠ T)
    (hRS : R ≠ S) (hRT : R ≠ T) (hST : S ≠ T)
    (hsupport : primeSupport F = {P, Q, R, S, T}) :
    ∃ a b c d e b1 c1 d1 e1 a2 c2 d2 e2 a3 b3 d3 e3
      a4 b4 c4 e4 a5 b5 c5 d5 : ℕ,
      a > 0 ∧ b > 0 ∧ c > 0 ∧ d > 0 ∧ e > 0 ∧
      eval 0 P = 1 ∧ eval 0 Q = 1 ∧ eval 0 R = 1 ∧ eval 0 S = 1 ∧
      geomSum P (2 * a) = Q ^ b1 * R ^ c1 * S ^ d1 * T ^ e1 ∧
      geomSum Q (2 * b) = P ^ a2 * R ^ c2 * S ^ d2 * T ^ e2 ∧
      geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S ^ d3 * T ^ e3 ∧
      geomSum S (2 * d) = P ^ a4 * Q ^ b4 * R ^ c4 * T ^ e4 ∧
      geomSum T (2 * e) = P ^ a5 * Q ^ b5 * R ^ c5 * S ^ d5 ∧
      2 * a = a2 + a3 + a4 + a5 ∧
      2 * b = b1 + b3 + b4 + b5 ∧
      2 * c = c1 + c2 + c4 + c5 ∧
      2 * d = d1 + d2 + d3 + d5 ∧
      2 * e = e1 + e2 + e3 + e4 ∧
      2 * a * P.natDegree =
        b1 * Q.natDegree + c1 * R.natDegree + d1 * S.natDegree + e1 * T.natDegree ∧
      2 * b * Q.natDegree =
        a2 * P.natDegree + c2 * R.natDegree + d2 * S.natDegree + e2 * T.natDegree ∧
      2 * c * R.natDegree =
        a3 * P.natDegree + b3 * Q.natDegree + d3 * S.natDegree + e3 * T.natDegree ∧
      2 * d * S.natDegree =
        a4 * P.natDegree + b4 * Q.natDegree + c4 * R.natDegree + e4 * T.natDegree ∧
      2 * e * T.natDegree =
        a5 * P.natDegree + b5 * Q.natDegree + c5 * R.natDegree + d5 * S.natDegree := by
  obtain ⟨a, b, c, d, e, hFpow, ha0, hb0, hc0, hd0, he0⟩ :=
    exists_even_five_pow_of_support hF0 hPerfect
      hP hPM hQ hQM hR hRM hS hSM hT hTM
      hPQ hPR hPS hPT hQR hQS hQT hRS hRT hST hsupport
  let G := P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c) * S ^ (2 * d) * T ^ (2 * e))
  have hFG : F = G := hFpow
  have hG0 : G ≠ 0 := by rw [← hFG]; exact hF0
  have hPerfectG : OddPerfectPolynomial G hG0 := hPerfect.cast hFG
  obtain ⟨b1, c1, d1, e1, a2, c2, d2, e2, a3, b3, d3, e3,
    a4, b4, c4, e4, a5, b5, c5, d5, hEqP, hEqQ, hEqR, hEqS, hEqT⟩ :=
    exists_five_local_equations (hF := hG0) hPerfectG
      hP hPM hQ hQM hR hRM hS hSM hT hTM
      hPQ hPR hPS hPT hQR hQS hQT hRS hRT hST
  have hcons := five_exponent_conservation_of_local_eq (hF := hG0) hPerfectG
      hP hPM hQ hQM hR hRM hS hSM hT hTM
      hPQ hPR hPS hPT hQR hQS hQT hRS hRT hST
      hEqP hEqQ hEqR hEqS hEqT
  have hdeg := five_natDegree_equations_of_local_eq
      hP hPM hQ hQM hR hRM hS hSM hT hTM hEqP hEqQ hEqR hEqS hEqT
  have hPmem : P ∈ primeSupport F := by rw [hsupport]; simp
  have hQmem : Q ∈ primeSupport F := by rw [hsupport]; simp
  have hRmem : R ∈ primeSupport F := by rw [hsupport]; simp
  have hSmem : S ∈ primeSupport F := by rw [hsupport]; simp
  have hP0 : eval 0 P = 1 :=
    hPerfect.eval_zero_prime_eq_one ((mem_primeSupport.mp hPmem))
  have hQ0 : eval 0 Q = 1 :=
    hPerfect.eval_zero_prime_eq_one ((mem_primeSupport.mp hQmem))
  have hR0 : eval 0 R = 1 :=
    hPerfect.eval_zero_prime_eq_one ((mem_primeSupport.mp hRmem))
  have hS0 : eval 0 S = 1 :=
    hPerfect.eval_zero_prime_eq_one ((mem_primeSupport.mp hSmem))
  exact ⟨a, b, c, d, e, b1, c1, d1, e1, a2, c2, d2, e2,
    a3, b3, d3, e3, a4, b4, c4, e4, a5, b5, c5, d5,
    ha0, hb0, hc0, hd0, he0, hP0, hQ0, hR0, hS0,
    hEqP, hEqQ, hEqR, hEqS, hEqT,
    hcons.1, hcons.2.1, hcons.2.2.1, hcons.2.2.2.1, hcons.2.2.2.2,
    hdeg.1, hdeg.2.1, hdeg.2.2.1, hdeg.2.2.2.1, hdeg.2.2.2.2⟩

end

end FormalDerivativeSylvester
