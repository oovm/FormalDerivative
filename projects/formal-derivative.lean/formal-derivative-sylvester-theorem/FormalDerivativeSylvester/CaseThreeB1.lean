import FormalDerivativeSylvester.CaseThreeA11
import FormalDerivativeSylvester.CaseThreeB2a

set_option maxHeartbeats 6400000

/-!
# Case 3B1a--3B1d 的排除

`b1=a2=0, d3=0, d1=d2=1`，故

* `E1=R^c1 S`，`E2=R^c2 S`；
* `2aδ=c1D+E`，`2bδ=c2D+E`；
* `c4=2c-c1-c2`。

当 `c1=c2` 时，`a=b` 且 `c4` 为偶数。S 行的加强导数间隙给出
`E<2δ`：`c1=c2=0` 直接与 `E=2aδ≥2δ` 矛盾；`c1=c2=1` 则与
`δ<D<E<2δ` 及 `D+E=2aδ` 矛盾。

当 `c1≠c2` 时，较大的行给出 `D+E=2vδ`，另一行给出 `E=2uδ`。
令 `k=v-u`，则 `D=2kδ`、`E=2uδ`，且 `D<E` 给出 `k<u`。
于是 `2k,2u` 是满足 `2≤2k<2u` 的正偶数，复用 3A11 的偶数倍
导数间隙矛盾即可。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

/-- B1b 的最后次数矛盾：`δ<D<E<2δ` 与 `D+E=2aδ` 不可能同时成立。 -/
theorem case3B1b_degree_contradiction
    {δ D E a : ℕ} (hδ : 0 < δ) (hδD : δ < D) (hDE : D < E)
    (hElt : E < 2 * δ) (hPdeg : 2 * a * δ = D + E) : False := by
  have hsumlo : 2 * δ < D + E := by omega
  have hsumhi : D + E < 4 * δ := by omega
  have hlo : 2 * δ < 2 * a * δ := by
    rw [hPdeg]
    exact hsumlo
  have hhi : 2 * a * δ < 4 * δ := by
    rw [hPdeg]
    exact hsumhi
  have hlo' : 2 < 2 * a := (Nat.mul_lt_mul_right hδ).mp hlo
  have hhi' : 2 * a < 4 := (Nat.mul_lt_mul_right hδ).mp hhi
  omega

/-- B1c/B1d 的统一形式：`E=2uδ`、`D+E=2vδ`，而 `D<E`。 -/
theorem case3B1_mixed_even_degree_contradiction
    {δ D E u v A c4 : ℕ} (hδ : 0 < δ) (hδD : δ < D)
    (hDE : D < E) (hE : E = 2 * u * δ) (hDplusE : D + E = 2 * v * δ)
    (hSdeg : 2 * E = A * δ + c4 * D)
    (hder : (c4 - 1) * D + (A - 2) * δ < E) : False := by
  have hDpos : 0 < D := by omega
  have hDE' : D + 2 * u * δ = 2 * v * δ := by
    rw [← hE]
    exact hDplusE
  have huv : u < v := by
    have hlt : 2 * u * δ < 2 * v * δ := by
      rw [← hDE']
      exact Nat.lt_add_of_pos_left hDpos
    have hlt' : 2 * u < 2 * v := (Nat.mul_lt_mul_right hδ).mp hlt
    omega
  have h2v : 2 * v = 2 * u + 2 * (v - u) := by omega
  have hD : D = (2 * (v - u)) * δ := by
    have hleft : D + 2 * u * δ = (2 * (v - u)) * δ + 2 * u * δ := by
      calc
        D + 2 * u * δ = 2 * v * δ := hDE'
        _ = (2 * u + 2 * (v - u)) * δ := by rw [h2v]
        _ = 2 * u * δ + (2 * (v - u)) * δ := by rw [Nat.add_mul]
        _ = (2 * (v - u)) * δ + 2 * u * δ := Nat.add_comm _ _
    exact Nat.add_right_cancel hleft
  have hkpos : 0 < v - u := by
    by_contra h
    have hk0 : v - u = 0 := by omega
    rw [hk0, Nat.zero_mul] at hD
    omega
  have hXY : 2 * (v - u) < 2 * u := by
    have hlt : (2 * (v - u)) * δ < (2 * u) * δ := by
      rw [← hD, ← hE]
      exact hDE
    exact (Nat.mul_lt_mul_right hδ).mp hlt
  rw [hD, hE] at hSdeg hder
  exact case3A11_even_multiples_derivative_contradiction
    hδ (by omega) hXY
    ⟨v - u, by omega⟩ ⟨u, by omega⟩ hSdeg hder

variable {P Q R S : F2Poly} {a b c d : ℕ}
variable {hF : P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c) * S ^ (2 * d)) ≠ 0}
variable {c1 c2 a3 b3 a4 b4 c4 : ℕ}

/-- 3B1 四个 `(c1,c2)` 组合的公共局部系统证明。 -/
theorem no_case3B1_c01_local_system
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
    (hc1 : c1 = 0 ∨ c1 = 1) (hc2 : c2 = 0 ∨ c2 = 1)
    (hE1 : geomSum P (2 * a) = R ^ c1 * S)
    (hE2 : geomSum Q (2 * b) = R ^ c2 * S)
    (hE3 : geomSum R (2 * c) = P ^ a3 * Q ^ b3)
    (hE4 : geomSum S (2 * d) = P ^ a4 * Q ^ b4 * R ^ c4) : False := by
  have hEqP : geomSum P (2 * a) = Q ^ 0 * R ^ c1 * S ^ 1 := by simpa using hE1
  have hEqQ : geomSum Q (2 * b) = P ^ 0 * R ^ c2 * S ^ 1 := by simpa using hE2
  have hEqR : geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S ^ 0 := by simpa using hE3
  obtain ⟨hd, _hdsum, _hd1, _hd2, _hd3⟩ := case3_d_eq_one
    hPerfect hP hPM hQ hQM hR hRM hS hSM
    hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt
    ha0 hb0 hc0 hd0 hEqP hEqQ hEqR
  have hEqS0 : geomSum S (2 * d) = P ^ a4 * Q ^ b4 * R ^ c4 := hE4
  obtain ⟨_, _, hconsR, _⟩ := four_exponent_conservation_of_local_eq
    hPerfect hP hPM hQ hQM hR hRM hS hSM
    hPQ hPR hPS hQR hQS hRS hEqP hEqQ hEqR hEqS0
  obtain ⟨hdegP, hdegQ, _hdegR, hdegS⟩ := four_natDegree_equations_of_local_eq
    hP hPM hQ hQM hR hRM hS hSM hPQdeg hEqP hEqQ hEqR hEqS0
  simp only [Nat.zero_mul, Nat.one_mul, zero_add] at hdegP hdegQ

  let δ := P.natDegree
  let D := R.natDegree
  let E := S.natDegree
  let A := a4 + b4
  have hδ : 0 < δ := natDegree_pos_of_monic_irreducible hP hPM
  have hδD : δ < D := by simpa [δ, D] using hPRlt
  have hDE : D < E := by simpa [D, E] using hRSlt
  have hPdeg : 2 * a * δ = c1 * D + E := by
    simpa [δ, D, E] using hdegP
  have hQdeg : 2 * b * δ = c2 * D + E := by
    simpa [δ, D, E] using hdegQ

  have hEqS2 : geomSum S 2 = P ^ a4 * Q ^ b4 * R ^ c4 := by simpa [hd] using hE4
  have hder0 := case3_general_derivative_gap
    hS hSM hP hQ hR hPQdeg hEqS2
  have hder : (c4 - 1) * D + (A - 2) * δ < E := by
    simpa [A, δ, D, E] using hder0
  rw [hd] at hdegS
  simp only [Nat.mul_one] at hdegS
  have hSdeg : 2 * E = A * δ + c4 * D := by
    calc
      2 * E = a4 * δ + b4 * δ + c4 * D := by
        simpa [δ, D, E] using hdegS
      _ = A * δ + c4 * D := by rw [← Nat.add_mul]

  rcases hc1 with hc10 | hc11
  · rcases hc2 with hc20 | hc21
    · -- B1a: c1=c2=0, hence c4=2c and E=2aδ.
      rw [hc10, Nat.zero_mul, zero_add] at hPdeg
      have hc4 : c4 = 2 * c := by omega
      have hc4Even : Even c4 := ⟨c, by omega⟩
      have hderEven0 := case3_even_c4_derivative_gap
        hS hSM hP hQ hR hPQdeg hc4Even hEqS2
      have hderEven : c4 * D + (A - 2) * δ < E := by
        simpa [A, δ, D, E] using hderEven0
      have hElt : E < 2 * δ := case3_even_c4_E_lt_two_delta hSdeg hderEven
      have hEge : 2 * δ ≤ E := by
        rw [← hPdeg]
        have hcoeff : 2 ≤ 2 * a := by omega
        exact Nat.mul_le_mul_right δ hcoeff
      omega
    · -- B1d: c1=0,c2=1.
      rw [hc10, Nat.zero_mul, zero_add] at hPdeg
      rw [hc21, Nat.one_mul] at hQdeg
      exact case3B1_mixed_even_degree_contradiction
        hδ hδD hDE hPdeg.symm hQdeg.symm hSdeg hder
  · rcases hc2 with hc20 | hc21
    · -- B1c: c1=1,c2=0.
      rw [hc11, Nat.one_mul] at hPdeg
      rw [hc20, Nat.zero_mul, zero_add] at hQdeg
      exact case3B1_mixed_even_degree_contradiction
        hδ hδD hDE hQdeg.symm hPdeg.symm hSdeg hder
    · -- B1b: c1=c2=1, hence c4=2c-2 and D+E=2aδ.
      rw [hc11, Nat.one_mul] at hPdeg
      have hc4 : c4 = 2 * c - 2 := by omega
      have hc4Even : Even c4 := ⟨c - 1, by omega⟩
      have hderEven0 := case3_even_c4_derivative_gap
        hS hSM hP hQ hR hPQdeg hc4Even hEqS2
      have hderEven : c4 * D + (A - 2) * δ < E := by
        simpa [A, δ, D, E] using hderEven0
      have hElt : E < 2 * δ := case3_even_c4_E_lt_two_delta hSdeg hderEven
      exact case3B1b_degree_contradiction hδ hδD hDE hElt hPdeg

/-- **Case 3B1a：** `c1=c2=0`。 -/
theorem no_case3B1a_local_system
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
    (hE1 : geomSum P (2 * a) = S)
    (hE2 : geomSum Q (2 * b) = S)
    (hE3 : geomSum R (2 * c) = P ^ a3 * Q ^ b3)
    (hE4 : geomSum S (2 * d) = P ^ a4 * Q ^ b4 * R ^ c4) : False := by
  exact no_case3B1_c01_local_system
    (c1 := 0) (c2 := 0) hPerfect hP hPM hQ hQM hR hRM hS hSM
    hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt ha0 hb0 hc0 hd0
    (Or.inl rfl) (Or.inl rfl) (by simpa using hE1) (by simpa using hE2) hE3 hE4

/-- **Case 3B1b：** `c1=c2=1`。 -/
theorem no_case3B1b_local_system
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
    (hE1 : geomSum P (2 * a) = R * S)
    (hE2 : geomSum Q (2 * b) = R * S)
    (hE3 : geomSum R (2 * c) = P ^ a3 * Q ^ b3)
    (hE4 : geomSum S (2 * d) = P ^ a4 * Q ^ b4 * R ^ c4) : False := by
  exact no_case3B1_c01_local_system
    (c1 := 1) (c2 := 1) hPerfect hP hPM hQ hQM hR hRM hS hSM
    hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt ha0 hb0 hc0 hd0
    (Or.inr rfl) (Or.inr rfl) (by simpa using hE1) (by simpa using hE2) hE3 hE4

/-- **Case 3B1c：** `c1=1,c2=0`。 -/
theorem no_case3B1c_local_system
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
    (hE1 : geomSum P (2 * a) = R * S)
    (hE2 : geomSum Q (2 * b) = S)
    (hE3 : geomSum R (2 * c) = P ^ a3 * Q ^ b3)
    (hE4 : geomSum S (2 * d) = P ^ a4 * Q ^ b4 * R ^ c4) : False := by
  exact no_case3B1_c01_local_system
    (c1 := 1) (c2 := 0) hPerfect hP hPM hQ hQM hR hRM hS hSM
    hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt ha0 hb0 hc0 hd0
    (Or.inr rfl) (Or.inl rfl) (by simpa using hE1) (by simpa using hE2) hE3 hE4

/-- **Case 3B1d：** `c1=0,c2=1`。 -/
theorem no_case3B1d_local_system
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
    (hE1 : geomSum P (2 * a) = S)
    (hE2 : geomSum Q (2 * b) = R * S)
    (hE3 : geomSum R (2 * c) = P ^ a3 * Q ^ b3)
    (hE4 : geomSum S (2 * d) = P ^ a4 * Q ^ b4 * R ^ c4) : False := by
  exact no_case3B1_c01_local_system
    (c1 := 0) (c2 := 1) hPerfect hP hPM hQ hQM hR hRM hS hSM
    hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt ha0 hb0 hc0 hd0
    (Or.inl rfl) (Or.inr rfl) (by simpa using hE1) (by simpa using hE2) hE3 hE4

end

end FormalDerivativeSylvester
