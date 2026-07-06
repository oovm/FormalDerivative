import FormalDerivativeSylvester.CaseThreeArithmetic
import FormalDerivativeSylvester.DerivativeDegreeBoundsRest

set_option maxHeartbeats 6400000

/-!
# Case 3A12a 的排除

`b1=1, a2=1, c2=0`，于是前两行分别为 `σ(P^{2a})=QR`、
`σ(Q^{2b})=PS`，且 `d3=1`。本文件只处理这个具体局部系统；
文献中的非线性消元由 `case3A12a_arithmetic` 完成。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

variable {P Q R S : F2Poly} {a b c d : ℕ}
variable {hF : P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c) * S ^ (2 * d)) ≠ 0}
variable {a3 b3 a4 b4 c4 : ℕ}

/-- **3A12a：** `σ(P^{2a})=QR`、`σ(Q^{2b})=PS`、
`σ(R^{2c})=P^{a3}Q^{b3}S` 时不存在奇完全候选。 -/
theorem no_case3A12a_local_system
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
    (hE2 : geomSum Q (2 * b) = P * S)
    (hE3 : geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S)
    (hE4 : geomSum S (2 * d) = P ^ a4 * Q ^ b4 * R ^ c4) : False := by
  have hEqP : geomSum P (2 * a) = Q ^ 1 * R ^ 1 * S ^ 0 := by simpa using hE1
  have hEqQ : geomSum Q (2 * b) = P ^ 1 * R ^ 0 * S ^ 1 := by simpa using hE2
  have hEqR : geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S ^ 1 := by simpa using hE3
  obtain ⟨hd, hdsum, hd1, hd2, hd3⟩ := case3_d_eq_one
    hPerfect hP hPM hQ hQM hR hRM hS hSM
    hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt ha0 hb0 hc0 hd0 hEqP hEqQ hEqR
  have hEqS : geomSum S 2 = P ^ a4 * Q ^ b4 * R ^ c4 := by simpa [hd] using hE4
  have hEqS0 : geomSum S (2 * d) = P ^ a4 * Q ^ b4 * R ^ c4 := hE4
  obtain ⟨hconsP, hconsQ, hconsR, _hconsS⟩ := four_exponent_conservation_of_local_eq
    hPerfect hP hPM hQ hQM hR hRM hS hSM
    hPQ hPR hPS hQR hQS hRS hEqP hEqQ hEqR hEqS0
  obtain ⟨hdegP, hdegQ, hdegR, hdegS⟩ := four_natDegree_equations_of_local_eq
    hP hPM hQ hQM hR hRM hS hSM hPQdeg hEqP hEqQ hEqR hEqS0
  simp only [Nat.one_mul, Nat.zero_mul, add_zero] at hdegP hdegQ hdegR hdegS

  let δ := P.natDegree
  let X := 2 * a - 1
  let Y := 2 * b - 1
  let U := a3 + b3
  let A := a4 + b4
  have hδ : 0 < δ := natDegree_pos_of_monic_irreducible hP hPM
  have haForm : 2 * a = X + 1 := by omega
  have hbForm : 2 * b = Y + 1 := by omega
  have hdegP' : (2 * a) * δ = δ + R.natDegree := by simpa [δ] using hdegP
  have hdegQ' : (2 * b) * δ = δ + S.natDegree := by
    simpa [δ, hPQdeg] using hdegQ
  have hDδ : R.natDegree = X * δ := by
    rw [haForm, Nat.add_mul, Nat.one_mul] at hdegP'
    omega
  have hEδ : S.natDegree = Y * δ := by
    rw [hbForm, Nat.add_mul, Nat.one_mul] at hdegQ'
    omega
  have hδD : δ < R.natDegree := hPRlt
  have hDE : R.natDegree < S.natDegree := hRSlt
  have hXgt1 : 1 < X := by
    rw [hDδ] at hδD
    by_contra h
    have hX1 : X ≤ 1 := by omega
    have hXδ : X * δ ≤ δ := by
      have hmul := Nat.mul_le_mul_right δ hX1
      simpa using hmul
    omega
  have hXY : X < Y := by
    apply (Nat.mul_lt_mul_right hδ).mp
    rwa [← hDδ, ← hEδ]
  have hXodd : Odd X := ⟨a - 1, by omega⟩
  have hYodd : Odd Y := ⟨b - 1, by omega⟩
  obtain ⟨c0, hc0⟩ := Nat.exists_eq_add_of_le (show 1 ≤ c by omega)
  have hc : c = c0 + 1 := by omega
  have hAplusU : A + U = X + Y := by omega
  have hRdeg : 2 * c * X = U + Y := by
    have hdeg : (2 * c) * R.natDegree = a3 * δ + b3 * δ + S.natDegree := hdegR
    rw [hDδ, hEδ] at hdeg
    apply (Nat.mul_right_cancel hδ)
    calc
      2 * c * X * δ = (2 * c) * (X * δ) := by ring
      _ = a3 * δ + b3 * δ + Y * δ := hdeg
      _ = (U + Y) * δ := by simp only [U]; rw [Nat.add_mul, Nat.add_mul]
  have hSdeg : 2 * (Y * δ) = A * δ + (2 * c - 1) * (X * δ) := by
    have hdeg : (2 * d) * S.natDegree = a4 * δ + b4 * δ + c4 * R.natDegree := hdegS
    rw [hd] at hdeg
    simp only [Nat.mul_one] at hdeg
    rw [hDδ] at hdeg
    have hc4 : c4 = 2 * c - 1 := by omega
    rw [hc4] at hdeg
    calc
      2 * (Y * δ) = 2 * S.natDegree := by rw [hEδ]
      _ = a4 * δ + b4 * δ + (2 * c - 1) * (X * δ) := hdeg
      _ = A * δ + (2 * c - 1) * (X * δ) := by
        simp only [A, Nat.add_mul]
  have hgen := natDegree_lt_of_geomSum_two_eq_three_pow_general
    hS hSM hP hQ hR hEqS
  rw [hDδ, hEδ] at hgen
  rw [← hPQdeg] at hgen
  have hAB : A - 2 ≤ (a4 - 1) + (b4 - 1) := by omega
  have hle : (A - 2) * δ ≤ ((a4 - 1) + (b4 - 1)) * δ :=
    Nat.mul_le_mul_right δ hAB
  have hder : Y * δ > (2 * c - 1 - 1) * (X * δ) + (A - 2) * δ := by
    have hgen' : ((a4 - 1) + (b4 - 1)) * δ + (c4 - 1) * (X * δ) < Y * δ := by
      rw [Nat.add_mul]
      exact hgen
    have hc4 : c4 = 2 * c - 1 := by omega
    rw [hc4] at hgen'
    nlinarith
  exact case3A12a_arithmetic hδ hXgt1 hXY hXodd hYodd hc
    hAplusU hRdeg hSdeg hder

/-- **3A12a 的完整二进制入口。** Q 行 `2bδ=d2E` 强制 `d2=1`，
进而 `d1=0`；P 行再由 `a>0` 强制 `c1=1`，故只有标准形状。 -/
theorem no_case3A12a_binary_local_system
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
    (hE2 : geomSum Q (2 * b) = P * S ^ d2)
    (hE3 : geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S)
    (hE4 : geomSum S (2 * d) = P ^ a4 * Q ^ b4 * R ^ c4) : False := by
  have hEqP : geomSum P (2 * a) = Q ^ 1 * R ^ c1 * S ^ d1 := by simpa using hE1
  have hEqQ : geomSum Q (2 * b) = P ^ 1 * R ^ 0 * S ^ d2 := by simpa using hE2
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
  obtain ⟨hdegP, hdegQ, _hdegR, _hdegS⟩ := four_natDegree_equations_of_local_eq
    hP hPM hQ hQM hR hRM hS hSM hPQdeg hEqP hEqQ hEqR hE4
  simp only [Nat.one_mul, Nat.zero_mul, add_zero] at hdegP hdegQ
  have hδ : 0 < P.natDegree := natDegree_pos_of_monic_irreducible hP hPM
  have hd2 : d2 = 1 := by
    by_contra hne
    have hd20 : d2 = 0 := by omega
    rw [hd20, Nat.zero_mul, add_zero] at hdegQ
    have h2b : 2 * b = 1 := by
      apply Nat.mul_right_cancel hδ
      simpa using hdegQ
    omega
  have hd1 : d1 = 0 := by omega
  have hc1 : c1 = 1 := by
    by_contra hne
    have hc10 : c1 = 0 := by omega
    rw [hc10, hd1] at hdegP
    simp only [Nat.zero_mul, add_zero] at hdegP
    have h2a : 2 * a = 1 := by
      apply Nat.mul_right_cancel hδ
      simpa using hdegP
    omega
  subst c1
  subst d1
  subst d2
  exact no_case3A12a_local_system
    hPerfect hP hPM hQ hQM hR hRM hS hSM
    hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt ha0 hb0 hc0 hd0
    (by simpa using hE1) (by simpa using hE2) hE3 hE4

end

end FormalDerivativeSylvester
