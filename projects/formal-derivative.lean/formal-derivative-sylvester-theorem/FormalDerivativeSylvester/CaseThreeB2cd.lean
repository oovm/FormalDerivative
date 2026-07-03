import FormalDerivativeSylvester.CaseThreeArithmetic
import FormalDerivativeSylvester.CaseThreeDerivativeGaps
import FormalDerivativeSylvester.CaseTwoLargeRow

set_option maxHeartbeats 6400000

/-!
# Case 3B2c/3B2d 的排除

公共数据为 `b1=a2=1`、`d1=d2=1`、`d3=0`，故 `d=1`。
B2c 取 `(c1,c2)=(1,0)`，B2d 取 `(0,1)`；两者在交换 `P,Q`、`a,b` 后
具有相同的次数算术。

记 `δ=deg P=deg Q`、`D=deg R`、`E=deg S`、`U=a3+b3`、`A=a4+b4`。
B2c 的前两行给出

* `2aδ=δ+D+E`；
* `2bδ=δ+E`。

于是 `E=(2b-1)δ`、`D=(2a-2b)δ`，且 `D>δ` 给出 `a>b`。
S 行的一般导数间隙与次数方程给出 `E<D+2δ`，从而 `a=2b-1`，
即 `D=2(b-1)δ`、`E=(2b-1)δ`。以下进一步由 R 行、指数守恒和 S 行
导数间隙排除剩余的全部 `b,c`。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

/-- B2c/B2d 共有的初始次数关系。 -/
theorem case3B2cd_initial_arithmetic
    {δ D E a b : ℕ} (hδ : 0 < δ) (hδD : δ < D)
    (hPdeg : 2 * a * δ = δ + D + E)
    (hQdeg : 2 * b * δ = δ + E) :
    E = (2 * b - 1) * δ ∧ D = (2 * a - 2 * b) * δ ∧ b < a := by
  have hb0 : 0 < b := by
    by_contra hb
    have hb1 : b = 0 := by omega
    rw [hb1, Nat.zero_mul] at hQdeg
    omega
  have hbForm : 2 * b = (2 * b - 1) + 1 := by omega
  have hE : E = (2 * b - 1) * δ := by
    rw [hbForm, Nat.add_mul, Nat.one_mul] at hQdeg
    omega
  have ha0 : 0 < a := by
    by_contra ha
    have ha1 : a = 0 := by omega
    rw [ha1, Nat.zero_mul] at hPdeg
    omega
  have haForm : 2 * a = (2 * a - 1) + 1 := by omega
  have hDE : D + E = (2 * a - 1) * δ := by
    rw [haForm, Nat.add_mul, Nat.one_mul] at hPdeg
    omega
  have hba : b < a := by
    have hDpos : 0 < D := by omega
    have hElt : E < (2 * a - 1) * δ := by
      rw [← hDE]
      omega
    rw [hE] at hElt
    have hcoef : 2 * b - 1 < 2 * a - 1 :=
      (Nat.mul_lt_mul_right hδ).mp hElt
    omega
  have h2aSplit : 2 * a = (2 * a - 2 * b) + 2 * b := by omega
  have hD : D = (2 * a - 2 * b) * δ := by
    rw [h2aSplit, Nat.add_mul] at hPdeg
    omega
  exact ⟨hE, hD, hba⟩

/-- 联立 `D<E` 与 `E<D+2δ` 后必有 `a=2b-1`，因此
`D=2(b-1)δ`、`E=(2b-1)δ`。 -/
theorem case3B2cd_relation_a
    {δ D E a b : ℕ} (hδ : 0 < δ)
    (hDE : D < E)
    (hEgap : E < D + 2 * δ)
    (hE : E = (2 * b - 1) * δ)
    (hD : D = (2 * a - 2 * b) * δ)
    (hba : b < a) :
    a = 2 * b - 1 ∧ D = 2 * (b - 1) * δ := by
  have hcoef : 2 * a - 2 * b = 2 * (b - 1) := by
    have hDltE : 2 * a - 2 * b < 2 * b - 1 := by
      apply (Nat.mul_lt_mul_right hδ).mp
      calc
        (2 * a - 2 * b) * δ = D := hD.symm
        _ < E := hDE
        _ = (2 * b - 1) * δ := hE
    have hEltD2 : 2 * b - 1 < (2 * a - 2 * b) + 2 := by
      apply (Nat.mul_lt_mul_right hδ).mp
      calc
        (2 * b - 1) * δ = E := hE.symm
        _ < D + 2 * δ := hEgap
        _ = ((2 * a - 2 * b) + 2) * δ := by rw [hD, Nat.add_mul]
    omega
  have ha : a = 2 * b - 1 := by omega
  exact ⟨ha, by rw [hD, hcoef]⟩

/-- `c>1` 时，`2cD=Uδ`、`D=2(b-1)δ`、`D<E`、`E=(2b-1)δ`
以及 `U+A=6b-4` 把参数压缩到唯一边界
`b=2,c=2,U=8,A=0,c4=3`。 -/
theorem case3B2cd_c_gt_one_arithmetic
    {δ D U A c c4 b : ℕ}
    (hδ : 0 < δ) (hδD : δ < D)
    (hDform : D = 2 * (b - 1) * δ)
    (hRdeg : 2 * c * D = U * δ)
    (hUplusA : U + A = 6 * b - 4)
    (hc4 : c4 = 2 * c - 1)
    (hc : 1 < c) :
    b = 2 ∧ c = 2 ∧ U = 8 ∧ A = 0 ∧ c4 = 3 := by
  have hbgt : 1 < b := by
    by_contra hb
    have hb1 : b ≤ 1 := by omega
    have hD0 : D = 0 := by
      rw [hDform]
      have hsub : b - 1 = 0 := by omega
      rw [hsub]
      ring
    omega
  obtain ⟨k, hbk⟩ : ∃ k, b = k + 2 := ⟨b - 2, by omega⟩
  subst b
  have hb1 : k + 2 - 1 = k + 1 := by omega
  rw [hb1] at hDform
  have hRdeg' : 4 * c * (k + 1) = U := by
    apply (Nat.mul_right_cancel hδ)
    calc
      (4 * c * (k + 1)) * δ = 2 * c * D := by rw [hDform]; ring
      _ = U * δ := hRdeg
  have hc2 : 2 ≤ c := by omega
  have hUlower : 8 * (k + 1) ≤ U := by
    rw [← hRdeg']
    have hmul := Nat.mul_le_mul_left (4 * (k + 1)) hc2
    simpa [mul_assoc, mul_comm, mul_left_comm] using hmul
  have hUupper : U ≤ 6 * k + 8 := by omega
  have hk0 : k = 0 := by omega
  subst k
  have hU4c : U = 4 * c := by simpa using hRdeg'.symm
  have hUplusA8 : U + A = 8 := by omega
  have hc2' : c = 2 := by omega
  have hU8 : U = 8 := by omega
  have hA0 : A = 0 := by omega
  have hc43 : c4 = 3 := by omega
  exact ⟨rfl, hc2', hU8, hA0, hc43⟩

/-- 唯一边界上 `A=0,c4=3`，一般导数间隙为 `2D<E`；
但 `D=2δ,E=3δ` 给出 `2D=4δ>3δ=E`，矛盾。 -/
theorem case3B2cd_last_degree_contradiction
    {δ D E A c4 : ℕ}
    (hDform : D = 2 * δ) (hEform : E = 3 * δ)
    (hA : A = 0) (hc4 : c4 = 3)
    (hder : (c4 - 1) * D + (A - 2) * δ < E) : False := by
  rw [hA, hc4] at hder
  norm_num at hder
  rw [hDform, hEform] at hder
  omega

variable {P Q R S : F2Poly} {a b c d : ℕ}
variable {hF : P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c) * S ^ (2 * d)) ≠ 0}
variable {a3 b3 a4 b4 c4 : ℕ}

/-- B2c 的完整局部系统排除。 -/
theorem no_case3B2c_local_system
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
    (hE1 : geomSum P (2 * a) = Q * R * S)
    (hE2 : geomSum Q (2 * b) = P * S)
    (hE3 : geomSum R (2 * c) = P ^ a3 * Q ^ b3)
    (hE4 : geomSum S (2 * d) = P ^ a4 * Q ^ b4 * R ^ c4) : False := by
  have hEqP : geomSum P (2 * a) = Q ^ 1 * R ^ 1 * S ^ 1 := by simpa using hE1
  have hEqQ : geomSum Q (2 * b) = P ^ 1 * R ^ 0 * S ^ 1 := by simpa using hE2
  have hEqR : geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S ^ 0 := by simpa using hE3
  obtain ⟨hd, _hdsum, _hd1, _hd2, _hd3⟩ := case3_d_eq_one
    hPerfect hP hPM hQ hQM hR hRM hS hSM
    hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt
    ha0 hb0 hc0 hd0 hEqP hEqQ hEqR
  have hEqS : geomSum S 2 = P ^ a4 * Q ^ b4 * R ^ c4 := by simpa [hd] using hE4
  have hEqS0 : geomSum S (2 * d) = P ^ a4 * Q ^ b4 * R ^ c4 := hE4
  obtain ⟨hconsP, hconsQ, hconsR, _hconsS⟩ := four_exponent_conservation_of_local_eq
    hPerfect hP hPM hQ hQM hR hRM hS hSM
    hPQ hPR hPS hQR hQS hRS hEqP hEqQ hEqR hEqS0
  obtain ⟨hdegP, hdegQ, hdegR, hdegS⟩ := four_natDegree_equations_of_local_eq
    hP hPM hQ hQM hR hRM hS hSM hPQdeg hEqP hEqQ hEqR hEqS0
  simp only [Nat.one_mul, Nat.zero_mul, add_zero] at hdegP hdegQ hdegR

  let δ := P.natDegree
  let D := R.natDegree
  let E := S.natDegree
  let U := a3 + b3
  let A := a4 + b4
  have hδ : 0 < δ := natDegree_pos_of_monic_irreducible hP hPM
  have hδD : δ < D := by simpa [δ, D] using hPRlt
  have hDE : D < E := by simpa [D, E] using hRSlt
  have hPdeg' : 2 * a * δ = δ + D + E := by simpa [δ, D, E] using hdegP
  have hQdeg' : 2 * b * δ = δ + E := by simpa [δ, E] using hdegQ
  have hRdeg : 2 * c * D = U * δ := by
    calc
      2 * c * D = a3 * δ + b3 * δ := by simpa [δ, D] using hdegR
      _ = U * δ := by rw [← Nat.add_mul]
  rw [hd] at hdegS
  simp only [Nat.mul_one] at hdegS
  have hSdeg : 2 * E = A * δ + c4 * D := by
    calc
      2 * E = a4 * δ + b4 * δ + c4 * D := by simpa [δ, D, E] using hdegS
      _ = A * δ + c4 * D := by rw [← Nat.add_mul]

  have hder : (c4 - 1) * D + (A - 2) * δ < E := by
    simpa [A, δ, D, E] using case3_general_derivative_gap
      hS hSM hP hQ hR hPQdeg hEqS
  have hc4pos : 0 < c4 := by omega
  have hEgap : E < D + 2 * δ :=
    case3_odd_c4_gap hc4pos hSdeg hder

  obtain ⟨hEform, hDform0, hba⟩ :=
    case3B2cd_initial_arithmetic hδ hδD hPdeg' hQdeg'
  obtain ⟨ha, hDform⟩ :=
    case3B2cd_relation_a hδ hDE hEgap hEform hDform0 hba
  have hc4 : c4 = 2 * c - 1 := by omega
  have h2a : 2 * a = 4 * b - 2 := by rw [ha]; omega
  have hUplusA : U + A = 6 * b - 4 := by
    unfold U A
    omega

  by_cases hc1 : c = 1
  · subst c
    have hR2 : geomSum R 2 = P ^ a3 * Q ^ b3 := by
      simpa using hE3
    exact no_geomSum_two_eq_two_pow_of_degree_lt
      hP hPM hQ hQM hR hRM hPQdeg hPRlt hR2
  · have hcgt : 1 < c := by omega
    obtain ⟨hb2, hc2, _hU8, hA0, hc43⟩ :=
      case3B2cd_c_gt_one_arithmetic hδ hδD hDform hRdeg hUplusA hc4 hcgt
    have hD2 : D = 2 * δ := by simpa [hb2] using hDform
    have hE3 : E = 3 * δ := by simpa [hb2] using hEform
    exact case3B2cd_last_degree_contradiction hD2 hE3 hA0 hc43 hder

/-- B2d 的完整局部系统排除。交换 `P,Q` 与 `a,b` 后归约到 B2c。 -/
theorem no_case3B2d_local_system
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
    (hE2 : geomSum Q (2 * b) = P * R * S)
    (hE3 : geomSum R (2 * c) = P ^ a3 * Q ^ b3)
    (hE4 : geomSum S (2 * d) = P ^ a4 * Q ^ b4 * R ^ c4) : False := by
  have hswapF : Q ^ (2 * b) * (P ^ (2 * a) * R ^ (2 * c) * S ^ (2 * d)) ≠ 0 := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using hF
  have hswapPerfect : OddPerfectPolynomial
      (Q ^ (2 * b) * (P ^ (2 * a) * R ^ (2 * c) * S ^ (2 * d))) hswapF := by
    simpa [OddPerfectPolynomial, mul_assoc, mul_comm, mul_left_comm] using hPerfect
  have hQPRlt : Q.natDegree < R.natDegree := by omega
  have hQPneq : Q ≠ P := fun h => hPQ h.symm
  have hQR' : Q ≠ R := hQR
  have hQS' : Q ≠ S := hQS
  have hPR' : P ≠ R := hPR
  have hPS' : P ≠ S := hPS
  have hPQdeg' : Q.natDegree = P.natDegree := hPQdeg.symm
  exact no_case3B2c_local_system
    (P := Q) (Q := P) (R := R) (S := S) (a := b) (b := a) (c := c) (d := d)
    (a3 := b3) (b3 := a3) (a4 := b4) (b4 := a4) (c4 := c4)
    hswapPerfect hQ hQM hP hPM hR hRM hS hSM
    hQPneq hQR' hQS' hPR' hPS' hRS
    hPQdeg' hQPRlt hRSlt hb0 ha0 hc0 hd0
    (by simpa [mul_comm] using hE2)
    (by simpa [mul_comm] using hE1)
    (by simpa [mul_comm] using hE3)
    (by simpa [mul_comm] using hE4)

end

end FormalDerivativeSylvester
