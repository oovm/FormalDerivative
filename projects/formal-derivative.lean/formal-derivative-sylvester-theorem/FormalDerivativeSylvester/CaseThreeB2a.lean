import FormalDerivativeSylvester.CaseThreeDerivativeGaps

set_option maxHeartbeats 6400000

/-!
# Case 3B2a 的排除

`b1=a2=1,c1=c2=0,d3=0,d1=d2=1`，故 E1=`QS`、E2=`PS`。
`c4=2c` 为偶数，S 行加强导数界与次数方程给出 `deg S<2δ`；
另一方面 P 行给出 `deg S=(2a-1)δ`，而 `δ<deg R<deg S` 迫使 `a>1`，
所以 `deg S≥3δ`，矛盾。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

/-- 偶数 `c4` 的 S 行次数方程与导数界推出 `E<2δ`。 -/
theorem case3_even_c4_E_lt_two_delta
    {δ D E A c4 : ℕ}
    (hSdeg : 2 * E = A * δ + c4 * D)
    (hder : c4 * D + (A - 2) * δ < E) : E < 2 * δ := by
  have hA : A ≤ (A - 2) + 2 := by omega
  have hAδ := Nat.mul_le_mul_right δ hA
  rw [Nat.add_mul] at hAδ
  have hEbound : 2 * E ≤ c4 * D + (A - 2) * δ + 2 * δ := by
    calc
      2 * E = A * δ + c4 * D := hSdeg
      _ ≤ ((A - 2) * δ + 2 * δ) + c4 * D :=
        Nat.add_le_add_right hAδ (c4 * D)
      _ = c4 * D + (A - 2) * δ + 2 * δ := by ring
  have hElt : 2 * E < E + 2 * δ := by
    calc
      2 * E ≤ c4 * D + (A - 2) * δ + 2 * δ := hEbound
      _ < E + 2 * δ := Nat.add_lt_add_right hder (2 * δ)
  omega

variable {P Q R S : F2Poly} {a b c d : ℕ}
variable {hF : P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c) * S ^ (2 * d)) ≠ 0}
variable {a3 b3 a4 b4 c4 : ℕ}

/-- **Case 3B2a** 的局部系统排除。 -/
theorem no_case3B2a_local_system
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
    (hE1 : geomSum P (2 * a) = Q * S)
    (hE2 : geomSum Q (2 * b) = P * S)
    (hE3 : geomSum R (2 * c) = P ^ a3 * Q ^ b3)
    (hE4 : geomSum S (2 * d) = P ^ a4 * Q ^ b4 * R ^ c4) : False := by
  have hEqP : geomSum P (2 * a) = Q ^ 1 * R ^ 0 * S ^ 1 := by simpa using hE1
  have hEqQ : geomSum Q (2 * b) = P ^ 1 * R ^ 0 * S ^ 1 := by simpa using hE2
  have hEqR : geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S ^ 0 := by simpa using hE3
  obtain ⟨hd, _hsum, _hd1, _hd2, _hd3⟩ := case3_d_eq_one
    hPerfect hP hPM hQ hQM hR hRM hS hSM
    hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt
    ha0 hb0 hc0 hd0 hEqP hEqQ hEqR
  have hEqS0 : geomSum S (2 * d) = P ^ a4 * Q ^ b4 * R ^ c4 := hE4
  obtain ⟨_, _, hconsR, _⟩ := four_exponent_conservation_of_local_eq
    hPerfect hP hPM hQ hQM hR hRM hS hSM
    hPQ hPR hPS hQR hQS hRS hEqP hEqQ hEqR hEqS0
  obtain ⟨hdegP, _hdegQ, _hdegR, hdegS⟩ := four_natDegree_equations_of_local_eq
    hP hPM hQ hQM hR hRM hS hSM hPQdeg hEqP hEqQ hEqR hEqS0
  simp only [Nat.one_mul, Nat.zero_mul, add_zero] at hdegP
  let δ := P.natDegree
  let D := R.natDegree
  let E := S.natDegree
  let A := a4 + b4
  have hδ : 0 < δ := natDegree_pos_of_monic_irreducible hP hPM
  have hdegP' : 2 * a * δ = δ + E := by simpa [δ, E] using hdegP
  have hEform : E = (2 * a - 1) * δ := by
    have haForm : 2 * a = (2 * a - 1) + 1 := by omega
    rw [haForm, Nat.add_mul, Nat.one_mul] at hdegP'
    omega
  have hEgtδ : δ < E := by omega
  have haGt1 : 1 < a := by
    by_contra h
    have ha1 : a = 1 := by omega
    rw [ha1] at hEform
    simp only [Nat.mul_one] at hEform
    omega
  have hE3δ : 3 * δ ≤ E := by
    rw [hEform]
    have hcoeff : 3 ≤ 2 * a - 1 := by omega
    have hmul := Nat.mul_le_mul_right δ hcoeff
    simpa using hmul
  have hc4 : c4 = 2 * c := by omega
  have hc4Even : Even c4 := ⟨c, by omega⟩
  have hEqS2 : geomSum S 2 = P ^ a4 * Q ^ b4 * R ^ c4 := by simpa [hd] using hE4
  have hder := case3_even_c4_derivative_gap
    hS hSM hP hQ hR hPQdeg hc4Even hEqS2
  change c4 * D + (A - 2) * δ < E at hder
  have hSdeg : 2 * E = A * δ + c4 * D := by
    rw [hd] at hdegS
    simp only [Nat.mul_one] at hdegS
    change 2 * E = a4 * δ + b4 * δ + c4 * D at hdegS
    rw [← Nat.add_mul] at hdegS
    exact hdegS
  have hE2δ := case3_even_c4_E_lt_two_delta hSdeg hder
  omega

end

end FormalDerivativeSylvester
