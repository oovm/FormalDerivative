import FormalDerivativeSylvester.CaseThreeB3Mixed
import FormalDerivativeSylvester.CaseThreeArithmetic
import FormalDerivativeSylvester.CaseThreeDerivativeGaps

set_option maxHeartbeats 6400000

/-!
# Case 3B3c/3B3d 的继续排除

公共配置为 `b1=1, a2=0, d1=d2=1, d3=0`，因此
`E1=Q R^c1 S`、`E2=R^c2 S`，且 `c1≠c2`。

记 `δ=deg P=deg Q`、`D=deg R`、`E=deg S`、`U=a3+b3`、`A=a4+b4`。
本文件首先核对自然数减法下的次数推导：

* B3c (`c1=1,c2=0`)：`E=2bδ`、`D+E=(2a-1)δ`、`b<a`。
  一般导数 gap 给出 `E<D+2δ`，结合 `D<E` 得 `a=2b`、
  `D=(2b-1)δ`、`E=2bδ`。
* B3d (`c1=0,c2=1`)：只能得到 `E=(2a-1)δ`、`D+E=2bδ`、`a≤b`。
  `E` 是 `δ` 的奇数倍，而 `D+E` 是 `δ` 的偶数倍；这与 `D<E`
  及同一 gap 矛盾。这里**没有** `E=2aδ` 这一关系。

进一步，R 行次数方程和 P/Q 指数守恒给出
`2cD=Uδ`、`U+A=2a+2b-1`，而 `c4=2c-1` 总为奇数。
B3c 中这迫使 `c=1`、`A=2b+1`；于是 `a4+b4` 为奇数，
至少一个指数为偶数，奇偶加强的 S 行导数界给出最终矛盾。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

/-- B3c 的一般导数 gap 与 `D<E<D+2δ` 强制 `a=2b`。 -/
theorem case3B3c_gap_arithmetic
    {δ D E a b : ℕ} (hδ : 0 < δ)
    (hDE : D < E) (hgap : E < D + 2 * δ)
    (hE : E = 2 * b * δ) (hDplusE : D + E = (2 * a - 1) * δ)
    (hba : b < a) : a = 2 * b ∧ D = (2 * b - 1) * δ := by
  have hbLe : 2 * b ≤ 2 * a - 1 := by omega
  have hcoefForm : 2 * a - 1 = (2 * a - 1 - 2 * b) + 2 * b := by omega
  have hsum : D + E = (2 * a - 1 - 2 * b) * δ + E := by
    calc
      D + E = (2 * a - 1) * δ := hDplusE
      _ = ((2 * a - 1 - 2 * b) + 2 * b) * δ :=
        congrArg (fun x : ℕ => x * δ) hcoefForm
      _ = (2 * a - 1 - 2 * b) * δ + 2 * b * δ := by rw [Nat.add_mul]
      _ = (2 * a - 1 - 2 * b) * δ + E := by rw [hE]
  have hD : D = (2 * a - 1 - 2 * b) * δ := Nat.add_right_cancel hsum
  have hsucc := eq_succ_of_multiple_degree_gap
    hδ hD hE hDE hgap
  have haEq : a = 2 * b := by omega
  constructor
  · exact haEq
  · have hk : 2 * (2 * b) - 1 - 2 * b = 2 * b - 1 := by omega
    rw [haEq] at hD
    rw [hk] at hD
    exact hD

/-- B3d 的纯奇偶/gap 矛盾。`D` 的系数与 `E=(2a-1)δ` 的系数之和为
偶数，故二者同奇偶；但 `D<E<D+2δ` 又强制两个系数相邻，奇偶性相反。 -/
theorem case3B3d_parity_gap_false
    {δ D E a b : ℕ} (hδ : 0 < δ) (_hδD : δ < D) (hDE : D < E)
    (hgap : E < D + 2 * δ)
    (hE : E = (2 * a - 1) * δ) (hDplusE : D + E = 2 * b * δ)
    (hab : a ≤ b) : False := by
  have haPos : 0 < a := by
    by_contra ha0
    have ha : a = 0 := by omega
    rw [ha] at hE
    simp at hE
    omega
  have hcoefLe : 2 * a - 1 ≤ 2 * b := by omega
  have hcoefForm : 2 * b = (2 * b - (2 * a - 1)) + (2 * a - 1) := by omega
  have hsum : D + E = (2 * b - (2 * a - 1)) * δ + E := by
    calc
      D + E = 2 * b * δ := hDplusE
      _ = ((2 * b - (2 * a - 1)) + (2 * a - 1)) * δ :=
        congrArg (fun x : ℕ => x * δ) hcoefForm
      _ = (2 * b - (2 * a - 1)) * δ + (2 * a - 1) * δ := by rw [Nat.add_mul]
      _ = (2 * b - (2 * a - 1)) * δ + E := by rw [hE]
  have hD : D = (2 * b - (2 * a - 1)) * δ := Nat.add_right_cancel hsum
  have hsucc := eq_succ_of_multiple_degree_gap
    hδ hD hE hDE hgap
  omega

/-- 若 `a4+b4` 为奇数，则二者至少一个为偶数。 -/
theorem case3_even_summand_of_odd_sum {a b : ℕ}
    (h : Odd (a + b)) : Even a ∨ Even b := by
  by_cases ha : Even a
  · exact Or.inl ha
  · right
    have hao : Odd a := Nat.not_even_iff_odd.mp ha
    obtain ⟨x, hx⟩ := hao
    obtain ⟨y, hy⟩ := h
    refine ⟨y - x, ?_⟩
    omega

/-- 至少一个 P/Q 指数为偶数时，奇偶加强导数界比一般界多保留一次 `δ`：
`(a4+b4-1)δ<E`。`c4` 项直接舍去，无需假设其奇偶。 -/
theorem case3_one_even_top_exponent_gap
    {P Q R S : F2Poly} {a4 b4 c4 : ℕ}
    (hS : Irreducible S) (hSM : S.Monic)
    (hP : Irreducible P) (hQ : Irreducible Q) (hR : Irreducible R)
    (hPQdeg : P.natDegree = Q.natDegree)
    (hEqS : geomSum S 2 = P ^ a4 * Q ^ b4 * R ^ c4)
    (heven : Even a4 ∨ Even b4) :
    (a4 + b4 - 1) * P.natDegree < S.natDegree := by
  have hgen := natDegree_lt_of_geomSum_two_eq_three_pow_parity
    hS hSM hP hQ hR hEqS
  rw [← hPQdeg] at hgen
  have hpfe_ge (n : ℕ) : n - 1 ≤ parityFactorExp n := by
    unfold parityFactorExp
    split_ifs <;> omega
  have hAB : a4 + b4 - 1 ≤ parityFactorExp a4 + parityFactorExp b4 := by
    rcases heven with ha4 | hb4
    · have hpa : parityFactorExp a4 = a4 := by
        simp [parityFactorExp, ha4]
      have hpb := hpfe_ge b4
      omega
    · have hpb : parityFactorExp b4 = b4 := by
        simp [parityFactorExp, hb4]
      have hpa := hpfe_ge a4
      omega
  have hle := Nat.mul_le_mul_right P.natDegree hAB
  calc
    (a4 + b4 - 1) * P.natDegree ≤
        (parityFactorExp a4 + parityFactorExp b4) * P.natDegree := hle
    _ = parityFactorExp a4 * P.natDegree +
        parityFactorExp b4 * P.natDegree := Nat.add_mul _ _ _
    _ ≤ parityFactorExp a4 * P.natDegree +
        parityFactorExp b4 * P.natDegree +
        parityFactorExp c4 * R.natDegree := Nat.le_add_right _ _
    _ < S.natDegree := hgen

/-- B3c 在 `a=2b`、`D=(2b-1)δ` 后的指数算术。R 行和总量守恒迫使
`c=1`、`U=4b-2`、`A=2b+1`。 -/
theorem case3B3c_exponent_arithmetic
    {δ D U A a b c : ℕ} (hδ : 0 < δ) (hb2 : 2 ≤ b)
    (ha : a = 2 * b) (hD : D = (2 * b - 1) * δ)
    (hRdeg : 2 * c * D = U * δ)
    (hUA : U + A + 1 = 2 * a + 2 * b) (hc : 0 < c) :
    c = 1 ∧ U = 4 * b - 2 ∧ A = 2 * b + 1 := by
  have hU : U = (2 * c) * (2 * b - 1) := by
    apply Nat.mul_right_cancel hδ
    calc
      U * δ = 2 * c * D := hRdeg.symm
      _ = (2 * c) * ((2 * b - 1) * δ) := by rw [hD]
      _ = (2 * c) * (2 * b - 1) * δ := by ring
  have hUA6 : U + A + 1 = 6 * b := by
    rw [ha] at hUA
    omega
  have hc1 : c = 1 := by
    by_contra hcne
    have hc2 : 2 ≤ c := by omega
    have h4le : 4 ≤ 2 * c := by omega
    have hmul := Nat.mul_le_mul_right (2 * b - 1) h4le
    have h4Xle : 4 * (2 * b - 1) ≤ U := by
      calc
        4 * (2 * b - 1) ≤ (2 * c) * (2 * b - 1) := hmul
        _ = U := hU.symm
    omega
  subst c
  have hU2 : U = 4 * b - 2 := by
    rw [hU]
    omega
  exact ⟨rfl, hU2, by omega⟩

variable {P Q R S : F2Poly} {a b c d : ℕ}
variable {hF : P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c) * S ^ (2 * d)) ≠ 0}
variable {a3 b3 a4 b4 c4 : ℕ}

/-- **3B3c：** `c1=1,c2=0`，即
`σ(P^{2a})=QRS`、`σ(Q^{2b})=S`、
`σ(R^{2c})=P^{a3}Q^{b3}`、`σ(S^{2d})=P^{a4}Q^{b4}R^{c4}`。 -/
theorem no_case3B3c_local_system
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
    (hE2 : geomSum Q (2 * b) = S)
    (hE3 : geomSum R (2 * c) = P ^ a3 * Q ^ b3)
    (hE4 : geomSum S (2 * d) = P ^ a4 * Q ^ b4 * R ^ c4) : False := by
  have hEqP : geomSum P (2 * a) = Q ^ 1 * R ^ 1 * S ^ 1 := by simpa using hE1
  have hEqQ : geomSum Q (2 * b) = P ^ 0 * R ^ 0 * S ^ 1 := by simpa using hE2
  have hEqR : geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S ^ 0 := by simpa using hE3
  obtain ⟨hd, _hdsum, _hd1, _hd2, _hd3⟩ := case3_d_eq_one
    hPerfect hP hPM hQ hQM hR hRM hS hSM
    hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt
    ha0 hb0 hc0 hd0 hEqP hEqQ hEqR
  have hEqS2 : geomSum S 2 = P ^ a4 * Q ^ b4 * R ^ c4 := by simpa [hd] using hE4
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
  have hPdeg : 2 * a * δ = δ + D + E := by simpa [δ, D, E] using hdegP
  have hQdeg : 2 * b * δ = E := by simpa [δ, E] using hdegQ
  obtain ⟨hDplusE, hE, hba⟩ :=
    case3B3c_degree_relation hδ hδD hPdeg hQdeg

  have hc4 : c4 = 2 * c - 1 := by omega
  have hc4pos : 0 < c4 := by omega
  rw [hd] at hdegS
  simp only [Nat.mul_one] at hdegS
  have hSdeg : 2 * E = A * δ + c4 * D := by
    calc
      2 * E = a4 * δ + b4 * δ + c4 * D := by
        simpa [δ, D, E] using hdegS
      _ = A * δ + c4 * D := by rw [← Nat.add_mul]
  have hderGeneral : (c4 - 1) * D + (A - 2) * δ < E := by
    simpa [δ, D, E, A] using case3_general_derivative_gap
      hS hSM hP hQ hR hPQdeg hEqS2
  have hgap : E < D + 2 * δ :=
    case3_odd_c4_gap hc4pos hSdeg hderGeneral
  obtain ⟨haEq, hD⟩ :=
    case3B3c_gap_arithmetic hδ hDE hgap hE hDplusE hba
  have hb2 : 2 ≤ b := by
    have hlt : 1 * δ < (2 * b - 1) * δ := by
      rw [Nat.one_mul]
      exact hδD.trans_eq hD
    have hcoef : 1 < 2 * b - 1 := (Nat.mul_lt_mul_right hδ).mp hlt
    omega

  have hRdeg : 2 * c * D = U * δ := by
    calc
      2 * c * D = a3 * δ + b3 * δ := by simpa [δ, D] using hdegR
      _ = U * δ := by rw [Nat.add_mul]
  have hUA : U + A + 1 = 2 * a + 2 * b := by
    unfold U A
    omega
  obtain ⟨_hc1, _hU, hA⟩ :=
    case3B3c_exponent_arithmetic hδ hb2 haEq hD hRdeg hUA hc0

  have hAodd : Odd (a4 + b4) := by
    have hAA : a4 + b4 = 2 * b + 1 := by
      simpa [A] using hA
    rw [hAA]
    exact ⟨b, by omega⟩
  have heven := case3_even_summand_of_odd_sum hAodd
  have hderEven := case3_one_even_top_exponent_gap
    hS hSM hP hQ hR hPQdeg hEqS2 heven
  change (A - 1) * δ < E at hderEven
  have hA1 : A - 1 = 2 * b := by omega
  rw [hA1, hE] at hderEven
  exact lt_irrefl _ hderEven

/-- **3B3d：** `c1=0,c2=1`，即
`σ(P^{2a})=QS`、`σ(Q^{2b})=RS`、
`σ(R^{2c})=P^{a3}Q^{b3}`、`σ(S^{2d})=P^{a4}Q^{b4}R^{c4}`。 -/
theorem no_case3B3d_local_system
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
    (hE2 : geomSum Q (2 * b) = R * S)
    (hE3 : geomSum R (2 * c) = P ^ a3 * Q ^ b3)
    (hE4 : geomSum S (2 * d) = P ^ a4 * Q ^ b4 * R ^ c4) : False := by
  have hEqP : geomSum P (2 * a) = Q ^ 1 * R ^ 0 * S ^ 1 := by simpa using hE1
  have hEqQ : geomSum Q (2 * b) = P ^ 0 * R ^ 1 * S ^ 1 := by simpa using hE2
  have hEqR : geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S ^ 0 := by simpa using hE3
  obtain ⟨hd, _hdsum, _hd1, _hd2, _hd3⟩ := case3_d_eq_one
    hPerfect hP hPM hQ hQM hR hRM hS hSM
    hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt
    ha0 hb0 hc0 hd0 hEqP hEqQ hEqR
  have hEqS2 : geomSum S 2 = P ^ a4 * Q ^ b4 * R ^ c4 := by simpa [hd] using hE4
  have hEqS0 : geomSum S (2 * d) = P ^ a4 * Q ^ b4 * R ^ c4 := hE4
  obtain ⟨_hconsP, _hconsQ, hconsR, _hconsS⟩ := four_exponent_conservation_of_local_eq
    hPerfect hP hPM hQ hQM hR hRM hS hSM
    hPQ hPR hPS hQR hQS hRS hEqP hEqQ hEqR hEqS0
  obtain ⟨hdegP, hdegQ, _hdegR, hdegS⟩ := four_natDegree_equations_of_local_eq
    hP hPM hQ hQM hR hRM hS hSM hPQdeg hEqP hEqQ hEqR hEqS0
  simp only [Nat.one_mul, Nat.zero_mul, zero_add, add_zero] at hdegP hdegQ

  let δ := P.natDegree
  let D := R.natDegree
  let E := S.natDegree
  let A := a4 + b4
  have hδ : 0 < δ := natDegree_pos_of_monic_irreducible hP hPM
  have hδD : δ < D := by simpa [δ, D] using hPRlt
  have hDE : D < E := by simpa [D, E] using hRSlt
  have hPdeg : 2 * a * δ = δ + E := by simpa [δ, E] using hdegP
  have hQdeg : 2 * b * δ = D + E := by simpa [δ, D, E] using hdegQ
  obtain ⟨hE, hDplusE, hab⟩ :=
    case3B3d_degree_relation hδ hδD hPdeg hQdeg

  have hc4 : c4 = 2 * c - 1 := by omega
  have hc4pos : 0 < c4 := by omega
  rw [hd] at hdegS
  simp only [Nat.mul_one] at hdegS
  have hSdeg : 2 * E = A * δ + c4 * D := by
    calc
      2 * E = a4 * δ + b4 * δ + c4 * D := by
        simpa [δ, D, E] using hdegS
      _ = A * δ + c4 * D := by rw [← Nat.add_mul]
  have hderGeneral : (c4 - 1) * D + (A - 2) * δ < E := by
    simpa [δ, D, E, A] using case3_general_derivative_gap
      hS hSM hP hQ hR hPQdeg hEqS2
  have hgap : E < D + 2 * δ :=
    case3_odd_c4_gap hc4pos hSdeg hderGeneral
  exact case3B3d_parity_gap_false hδ hδD hDE hgap hE hDplusE hab

end

end FormalDerivativeSylvester
