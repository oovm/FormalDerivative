import FormalDerivativeSylvester.CaseThreeA12a
import FormalDerivativeSylvester.CaseThreeDerivativeGaps

set_option maxHeartbeats 6400000

/-!
# Case 3A12b 的排除

`b1=1, a2=1, c2=1`，于是前两行分别为 `σ(P^{2a})=QR`、
`σ(Q^{2b})=PRS`，且 `d3=1`。由 R 位指数守恒得到
`c4=2c-2`，所以 `c4` 为偶数，可以使用 S 行的加强导数间隙。
本文件只处理这个具体局部系统。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

/-- 偶数 `c4` 的加强间隙与 S 行次数方程的纯算术矛盾。

若 `D=deg R`、`E=deg S`，则 `A≤(A-2)+2` 给出
`2E ≤ c4D+(A-2)δ+2δ`；而加强间隙要求
`c4D+(A-2)δ<E`，故 `E<2δ`。另一方面，本分支有
`2δ≤D<E`，直接矛盾。 -/
theorem case3A12b_even_c4_arithmetic
    {δ D E A c4 : ℕ}
    (hD : 2 * δ ≤ D) (hDE : D < E)
    (hSdeg : 2 * E = A * δ + c4 * D)
    (hder : c4 * D + (A - 2) * δ < E) : False := by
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
  have hE2 : E < 2 * δ := by omega
  omega

variable {P Q R S : F2Poly} {a b c d : ℕ}
variable {hF : P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c) * S ^ (2 * d)) ≠ 0}
variable {a3 b3 a4 b4 c4 : ℕ}

/-- **3A12b：** `σ(P^{2a})=QR`、`σ(Q^{2b})=PRS`、
`σ(R^{2c})=P^{a3}Q^{b3}S` 时不存在奇完全候选。 -/
theorem no_case3A12b_local_system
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
    (hE1 : geomSum P (2 * a) = Q * R)
    (hE2 : geomSum Q (2 * b) = P * R * S)
    (hE3 : geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S)
    (hE4 : geomSum S (2 * d) = P ^ a4 * Q ^ b4 * R ^ c4) : False := by
  have hEqP : geomSum P (2 * a) = Q ^ 1 * R ^ 1 * S ^ 0 := by simpa using hE1
  have hEqQ : geomSum Q (2 * b) = P ^ 1 * R ^ 1 * S ^ 1 := by simpa using hE2
  have hEqR : geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S ^ 1 := by simpa using hE3
  obtain ⟨hd, _hdsum, _hd1, _hd2, _hd3⟩ := case3_d_eq_one
    hPerfect hP hPM hQ hQM hR hRM hS hSM
    hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt ha0 hb0 hc0 hd0 hEqP hEqQ hEqR
  have hEqS : geomSum S 2 = P ^ a4 * Q ^ b4 * R ^ c4 := by simpa [hd] using hE4
  have hEqS0 : geomSum S (2 * d) = P ^ a4 * Q ^ b4 * R ^ c4 := hE4
  obtain ⟨_hconsP, _hconsQ, hconsR, _hconsS⟩ := four_exponent_conservation_of_local_eq
    hPerfect hP hPM hQ hQM hR hRM hS hSM
    hPQ hPR hPS hQR hQS hRS hEqP hEqQ hEqR hEqS0
  obtain ⟨hdegP, _hdegQ, _hdegR, hdegS⟩ := four_natDegree_equations_of_local_eq
    hP hPM hQ hQM hR hRM hS hSM hPQdeg hEqP hEqQ hEqR hEqS0
  simp only [Nat.one_mul, Nat.zero_mul, add_zero] at hdegP

  let δ := P.natDegree
  let X := 2 * a - 1
  let A := a4 + b4
  have hδ : 0 < δ := natDegree_pos_of_monic_irreducible hP hPM
  have haForm : 2 * a = X + 1 := by omega
  have hdegP' : (2 * a) * δ = δ + R.natDegree := by simpa [δ] using hdegP
  have hDδ : R.natDegree = X * δ := by
    rw [haForm, Nat.add_mul, Nat.one_mul] at hdegP'
    omega
  have hXgt1 : 1 < X := by
    apply (Nat.mul_lt_mul_right hδ).mp
    rw [Nat.one_mul, ← hDδ]
    exact hPRlt
  have hD : 2 * δ ≤ R.natDegree := by
    rw [hDδ]
    have hX2 : 2 ≤ X := by omega
    have hmul := Nat.mul_le_mul_right δ hX2
    simpa using hmul

  have hc4 : c4 = 2 * c - 2 := by omega
  have hc4Even : Even c4 := by
    rw [hc4]
    exact ⟨c - 1, by omega⟩
  have hder : c4 * R.natDegree + (A - 2) * δ < S.natDegree := by
    simpa [A, δ] using case3_even_c4_derivative_gap
      hS hSM hP hQ hR hPQdeg hc4Even hEqS
  have hSdeg : 2 * S.natDegree = A * δ + c4 * R.natDegree := by
    rw [hd] at hdegS
    simp only [Nat.mul_one] at hdegS
    calc
      2 * S.natDegree = a4 * P.natDegree + b4 * P.natDegree + c4 * R.natDegree :=
        hdegS
      _ = (a4 + b4) * P.natDegree + c4 * R.natDegree := by rw [Nat.add_mul]
      _ = A * δ + c4 * R.natDegree := by simp [A, δ]
  exact case3A12b_even_c4_arithmetic hD hRSlt hSdeg hder

/-- **3A12b 的完整二进制入口。** `d2=1` 时次数方程迫使 `d1=0,c1=1`；
`d2=0,d1=1` 时交换 P/Q，并按 `c1=0/1` 归入 3A12a 或本文件的已证形状。 -/
theorem no_case3A12b_binary_local_system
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
    (hE1 : geomSum P (2 * a) = Q * R ^ c1 * S ^ d1)
    (hE2 : geomSum Q (2 * b) = P * R * S ^ d2)
    (hE3 : geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S)
    (hE4 : geomSum S (2 * d) = P ^ a4 * Q ^ b4 * R ^ c4) : False := by
  have hEqP : geomSum P (2 * a) = Q ^ 1 * R ^ c1 * S ^ d1 := by simpa using hE1
  have hEqQ : geomSum Q (2 * b) = P ^ 1 * R ^ 1 * S ^ d2 := by simpa using hE2
  have hEqR : geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S ^ 1 := by simpa using hE3
  obtain ⟨_hd, hdsum, _hd1, hd2le, _hd3le⟩ := case3_d_eq_one
    hPerfect hP hPM hQ hQM hR hRM hS hSM
    hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt
    ha0 hb0 hc0 hd0 hEqP hEqQ hEqR
  have hdsum' : d1 + d2 = 1 := by omega
  have hc1le : c1 ≤ 1 := by
    have hbound := exponent_le_one_of_geomSum_eq_three_pow_degree_le
      hP hPM hQ hQM hR hRM hS hSM hPQ hPR hPS
      hPQdeg.le hPRlt.le (hPRlt.le.trans hRSlt.le) ha0 hEqP
    exact hbound.2.1
  obtain ⟨hdegP, _hdegQ, _hdegR, _hdegS⟩ := four_natDegree_equations_of_local_eq
    hP hPM hQ hQM hR hRM hS hSM hPQdeg hEqP hEqQ hEqR hE4
  simp only [Nat.one_mul] at hdegP
  by_cases hd2 : d2 = 1
  · have hd1 : d1 = 0 := by omega
    have hc1 : c1 = 1 := by
      by_contra hne
      have hc10 : c1 = 0 := by omega
      rw [hc10, hd1] at hdegP
      simp only [Nat.zero_mul, add_zero] at hdegP
      have h2a : 2 * a = 1 := by
        apply Nat.mul_right_cancel (natDegree_pos_of_monic_irreducible hP hPM)
        simpa using hdegP
      omega
    subst c1
    subst d1
    subst d2
    exact no_case3A12b_local_system
      hPerfect hP hPM hQ hQM hR hRM hS hSM
      hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt ha0 hb0 hc0 hd0
      (by simpa using hE1) (by simpa using hE2) hE3 hE4
  · have hd20 : d2 = 0 := by omega
    have hd1 : d1 = 1 := by omega
    subst d1
    subst d2
    let G := Q ^ (2 * b) * (P ^ (2 * a) * R ^ (2 * c) * S ^ (2 * d))
    have hFG : P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c) * S ^ (2 * d)) = G := by
      dsimp [G]
      ring
    have hG0 : G ≠ 0 := by rw [← hFG]; exact hF
    have hPerfectG : OddPerfectPolynomial G hG0 := hPerfect.cast hFG
    have hE3swap : geomSum R (2 * c) = Q ^ b3 * P ^ a3 * S := by
      rw [hE3]
      ring
    have hE4swap : geomSum S (2 * d) = Q ^ b4 * P ^ a4 * R ^ c4 := by
      rw [hE4]
      ring
    rcases Nat.lt_or_ge c1 1 with hc1lt | hc1ge
    · have hc10 : c1 = 0 := by omega
      subst c1
      exact no_case3A12a_local_system
        (P := Q) (Q := P) (a := b) (b := a) (c := c) (d := d)
        (a3 := b3) (b3 := a3) (a4 := b4) (b4 := a4)
        hPerfectG hQ hQM hP hPM hR hRM hS hSM
        (fun h => hPQ h.symm) hQR hQS hPR hPS hRS
        hPQdeg.symm (by rw [← hPQdeg]; exact hPRlt) hRSlt
        hb0 ha0 hc0 hd0
        (by simpa using hE2) (by simpa using hE1) hE3swap hE4swap
    · have hc11 : c1 = 1 := by omega
      subst c1
      exact no_case3A12b_local_system
        (P := Q) (Q := P) (a := b) (b := a) (c := c) (d := d)
        (a3 := b3) (b3 := a3) (a4 := b4) (b4 := a4)
        hPerfectG hQ hQM hP hPM hR hRM hS hSM
        (fun h => hPQ h.symm) hQR hQS hPR hPS hRS
        hPQdeg.symm (by rw [← hPQdeg]; exact hPRlt) hRSlt
        hb0 ha0 hc0 hd0
        (by simpa using hE2) (by simpa using hE1) hE3swap hE4swap

end

end FormalDerivativeSylvester
