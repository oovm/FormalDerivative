import FormalDerivativeSylvester.CaseThreeB4Easy
import FormalDerivativeSylvester.CaseThreeDerivativeGaps
import FormalDerivativeSylvester.CaseTwoLargeRow

set_option maxHeartbeats 6400000

/-!
# Case 3B4* 的混合 `c1≠c2` 组合

此时 `c1+c2=1`，故 `c4=2c-1` 为奇数。记 `D=xδ`、`E=yδ`，其中
`δ=deg P=deg Q`。S 行次数方程与一般导数间隙先把局面压缩到 `y=x+1`、
`c4=1`、`c=1`、`A=a4+b4=x+2`，否则直接矛盾。

- `(c1,c2)=(1,0)` 时 `x,y` 都是奇数，与 `y=x+1` 矛盾；
- `(c1,c2)=(0,1)` 时得到 `c=1`，于是 R 行为 `σ(R²)=P^a3Q^b3`，
  由 `no_geomSum_two_eq_two_pow_of_degree_lt` 排除。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

/-- 混合 B4 的最后自然数消元。 -/
theorem case3B4_mixedC_arithmetic
    {x y c c4 A : ℕ} (hx1 : 1 < x) (hxy : x < y)
    (hc : 0 < c) (hc4 : c4 = 2 * c - 1)
    (hc4Odd : Odd c4)
    (hSdeg : 2 * y = A + c4 * x)
    (hder : (c4 - 1) * x + (A - 2) < y) :
    c = 1 ∧ c4 = 1 ∧ y = x + 1 ∧ A = x + 2 := by
  have hc4pos : 0 < c4 := by omega
  have hc4split : c4 * x = (c4 - 1) * x + x := by
    let k := c4 - 1
    have hc4eq : c4 = k + 1 := by omega
    calc
      c4 * x = (k + 1) * x := by rw [hc4eq]
      _ = k * x + x := by rw [Nat.add_mul, Nat.one_mul]
      _ = (c4 - 1) * x + x := by rfl
  by_cases hA2 : 2 ≤ A
  · have hAform : A = (A - 2) + 2 := by omega
    have hS' : 2 * y = (A - 2) + 2 + ((c4 - 1) * x + x) := by
      rw [hAform, hc4split] at hSdeg
      exact hSdeg
    have hy_lt : y < x + 2 := by omega
    have hyform : y = x + 1 := by omega
    have hc4one : c4 = 1 := by
      by_contra hne
      have hc4ge3 : 3 ≤ c4 := by
        obtain ⟨k, hk⟩ := hc4Odd
        omega
      have hmul := Nat.mul_le_mul_right x hc4ge3
      rw [hyform] at hSdeg
      omega
    have hc1 : c = 1 := by omega
    have hA : A = x + 2 := by
      rw [hyform, hc4one, Nat.one_mul] at hSdeg
      omega
    exact ⟨hc1, hc4one, hyform, hA⟩
  · have hA1 : A ≤ 1 := by omega
    rw [hc4split] at hSdeg
    have hA2zero : A - 2 = 0 := by omega
    rw [hA2zero, add_zero] at hder
    omega

/-- 给定 `D=xδ,E=yδ` 后，S 行次数与导数间隙给出 `c=1`。 -/
theorem case3B4_mixedC_s_row_reduction
    {P Q R S : F2Poly} {a4 b4 c4 c d x y : ℕ}
    (hS : Irreducible S) (hSM : S.Monic)
    (hP : Irreducible P) (hQ : Irreducible Q) (hR : Irreducible R)
    (hPM : P.Monic) (hPQdeg : P.natDegree = Q.natDegree)
    (hPRlt : P.natDegree < R.natDegree)
    (hRSlt : R.natDegree < S.natDegree)
    (hd : d = 1) (hc0 : 0 < c) (hc4 : c4 = 2 * c - 1)
    (hD : R.natDegree = x * P.natDegree)
    (hE : S.natDegree = y * P.natDegree)
    (hdegS : (2 * d) * S.natDegree =
      a4 * P.natDegree + b4 * P.natDegree + c4 * R.natDegree)
    (hEqS2 : geomSum S 2 = P ^ a4 * Q ^ b4 * R ^ c4) :
    c = 1 ∧ c4 = 1 ∧ y = x + 1 ∧ a4 + b4 = x + 2 := by
  let δ := P.natDegree
  have hδ : 0 < δ := natDegree_pos_of_monic_irreducible hP hPM
  have hx1 : 1 < x := by
    apply (Nat.mul_lt_mul_right hδ).mp
    have hlt : 1 * δ < x * δ := by
      simpa [δ, hD] using hPRlt
    exact hlt
  have hxy : x < y := by
    apply (Nat.mul_lt_mul_right hδ).mp
    simpa [δ, hD, hE] using hRSlt
  have hc4Odd : Odd c4 := ⟨c - 1, by omega⟩
  have hdegS' := hdegS
  rw [hd] at hdegS'
  simp only [Nat.mul_one] at hdegS'
  rw [hE, hD] at hdegS'
  have hSdegδ : (2 * y) * δ = (a4 + b4 + c4 * x) * δ := by
    calc
      (2 * y) * δ = 2 * (y * δ) := by ring
      _ = a4 * δ + b4 * δ + c4 * (x * δ) := by simpa [δ] using hdegS'
      _ = (a4 + b4 + c4 * x) * δ := by rw [Nat.add_mul, Nat.add_mul]; ring
  have hSdeg : 2 * y = a4 + b4 + c4 * x := Nat.mul_right_cancel hδ hSdegδ
  have hder0 := case3_general_derivative_gap
    hS hSM hP hQ hR hPQdeg hEqS2
  rw [hD, hE] at hder0
  have hderδ : ((c4 - 1) * x + ((a4 + b4) - 2)) * δ < y * δ := by
    calc
      ((c4 - 1) * x + ((a4 + b4) - 2)) * δ =
          (c4 - 1) * (x * δ) + ((a4 + b4) - 2) * δ := by ring
      _ < y * δ := by simpa [δ] using hder0
  have hder : (c4 - 1) * x + ((a4 + b4) - 2) < y :=
    (Nat.mul_lt_mul_right hδ).mp hderδ
  exact case3B4_mixedC_arithmetic hx1 hxy hc0 hc4 hc4Odd hSdeg hder

variable {P Q R S : F2Poly} {a b c d : ℕ}
variable {hF : P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c) * S ^ (2 * d)) ≠ 0}
variable {c1 c2 d3 a3 b3 a4 b4 c4 : ℕ}

/-- **Case 3B4\* 混合 `c1+c2=1` 的完整排除。** -/
theorem no_case3B4_mixedC_local_system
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
    (hcsum : c1 + c2 = 1)
    (hE1 : geomSum P (2 * a) = R ^ c1 * S)
    (hE2 : geomSum Q (2 * b) = P * R ^ c2 * S)
    (hE3 : geomSum R (2 * c) = P ^ a3 * Q ^ b3)
    (hE4 : geomSum S (2 * d) = P ^ a4 * Q ^ b4 * R ^ c4) : False := by
  have hEqP : geomSum P (2 * a) = Q ^ 0 * R ^ c1 * S ^ 1 := by simpa using hE1
  have hEqQ : geomSum Q (2 * b) = P ^ 1 * R ^ c2 * S ^ 1 := by simpa using hE2
  have hEqR : geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S ^ 0 := by simpa using hE3
  obtain ⟨hd, _hdsum, _hd1le, _hd2le, _hd3le⟩ := case3_d_eq_one
    hPerfect hP hPM hQ hQM hR hRM hS hSM
    hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt
    ha0 hb0 hc0 hd0 hEqP hEqQ hEqR
  have hEqS0 : geomSum S (2 * d) = P ^ a4 * Q ^ b4 * R ^ c4 := hE4
  obtain ⟨_hconsP, _hconsQ, hconsR, _hconsS⟩ :=
    four_exponent_conservation_of_local_eq
      hPerfect hP hPM hQ hQM hR hRM hS hSM
      hPQ hPR hPS hQR hQS hRS hEqP hEqQ hEqR hEqS0
  have hc4eq : c4 = 2 * c - 1 := by
    have hcR : 2 * c = c1 + c2 + c4 := by simpa using hconsR
    omega
  obtain ⟨hdegP, hdegQ, _hdegR, hdegS⟩ := four_natDegree_equations_of_local_eq
    hP hPM hQ hQM hR hRM hS hSM hPQdeg hEqP hEqQ hEqR hEqS0
  have hδ : 0 < P.natDegree := natDegree_pos_of_monic_irreducible hP hPM
  have hRpos : 0 < R.natDegree := natDegree_pos_of_monic_irreducible hR hRM
  have hEqS2 : geomSum S 2 = P ^ a4 * Q ^ b4 * R ^ c4 := by simpa [hd] using hE4
  have hcases : (c1 = 1 ∧ c2 = 0) ∨ (c1 = 0 ∧ c2 = 1) := by omega
  rcases hcases with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
  · subst c1
    subst c2
    simp only [Nat.one_mul, Nat.zero_mul, zero_add, add_zero] at hdegP hdegQ
    let y := 2 * b - 1
    let x := 2 * a - y
    have hbform : 2 * b = y + 1 := by omega
    have hE : S.natDegree = y * P.natDegree := by
      rw [hbform, Nat.add_mul, Nat.one_mul] at hdegQ
      omega
    have hdegP' : 2 * a * P.natDegree = R.natDegree + y * P.natDegree := by
      rw [hE] at hdegP
      exact hdegP
    have hylt : y < 2 * a := by
      apply (Nat.mul_lt_mul_right hδ).mp
      omega
    have hxform : 2 * a = x + y := by omega
    have hD : R.natDegree = x * P.natDegree := by
      rw [hxform, Nat.add_mul] at hdegP'
      omega
    obtain ⟨hc, _hc4, hy, _hA⟩ := case3B4_mixedC_s_row_reduction
      hS hSM hP hQ hR hPM hPQdeg hPRlt hRSlt hd hc0 hc4eq hD hE hdegS hEqS2
    rw [hy] at hxform
    omega
  · subst c1
    subst c2
    simp only [Nat.one_mul, Nat.zero_mul, zero_add, add_zero] at hdegP hdegQ
    let y := 2 * a
    let x := 2 * b - 1 - y
    have hE : S.natDegree = y * P.natDegree := by
      dsimp [y]
      exact hdegP.symm
    have hdegQ' : 2 * b * P.natDegree =
        P.natDegree + R.natDegree + y * P.natDegree := by
      rw [hE] at hdegQ
      exact hdegQ
    have h2bform : 2 * b = (2 * b - 1) + 1 := by omega
    have hdegQ'' : (2 * b - 1) * P.natDegree = R.natDegree + y * P.natDegree := by
      rw [h2bform, Nat.add_mul, Nat.one_mul] at hdegQ'
      omega
    have hylt : y < 2 * b - 1 := by
      apply (Nat.mul_lt_mul_right hδ).mp
      rw [hdegQ'']
      omega
    have hxform : 2 * b = x + y + 1 := by omega
    have hD : R.natDegree = x * P.natDegree := by
      rw [hxform] at hdegQ'
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at hdegQ'
      omega
    obtain ⟨hc, _hc4, _hy, _hA⟩ := case3B4_mixedC_s_row_reduction
      hS hSM hP hQ hR hPM hPQdeg hPRlt hRSlt hd hc0 hc4eq hD hE hdegS hEqS2
    have hEqR2 : geomSum R 2 = P ^ a3 * Q ^ b3 := by
      rw [hc] at hE3
      exact hE3
    exact no_geomSum_two_eq_two_pow_of_degree_lt
      hP hPM hQ hQM hR hRM hPQdeg hPRlt hEqR2

end

end FormalDerivativeSylvester
