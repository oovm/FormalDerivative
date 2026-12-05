import FormalDerivativeSylvester.CaseThreeDerivativeGaps

set_option maxHeartbeats 6400000

/-!
# Case 3B2b 的排除

`d3=0, d1=d2=1`，且 `b1=1, a2=1, c1=c2=1`。于是

* `σ(P^{2a})=QRS`，`σ(Q^{2b})=PRS`；
* `σ(R^{2c})=P^{a3}Q^{b3}`；
* `σ(S^2)=P^{a4}Q^{b4}R^{c4}`，其中 `c4=2c-2` 为偶数。

记 `δ=deg P=deg Q`、`D=deg R`、`E=deg S`、`U=a3+b3`、`A=a4+b4`。
本文件先完成文献 4.4 的全部次数算术，再装配四行指数守恒、次数方程和
偶数 `c4` 的导数间隙。`c>1` 时两个可能的指数组合统一归结为 `A=1`，
并由 `2D<E` 与 `4D=5δ`、`4E=7δ` 矛盾；`c=1` 时直接得到 `2<U<3`。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

/-- 偶数 `c4` 的加强间隙先给出 `E<2δ`，再由 `D<E`、`δ<D` 和
`D+E=(2a-1)δ` 得 `a=2`。 -/
theorem case3B2b_even_c4_initial_arithmetic
    {δ D E A c4 a : ℕ}
    (hδ : 0 < δ) (hδD : δ < D) (hDE : D < E) (ha0 : 0 < a)
    (hDplusE : D + E = (2 * a - 1) * δ)
    (hSdeg : 2 * E = A * δ + c4 * D)
    (hder : c4 * D + (A - 2) * δ < E) : a = 2 := by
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
  have hD2 : D < 2 * δ := by omega
  have hsum_lt : D + E < 4 * δ := by omega
  have hcoef : 2 * a - 1 < 4 := by
    apply (Nat.mul_lt_mul_right hδ).mp
    calc
      (2 * a - 1) * δ = D + E := hDplusE.symm
      _ < 4 * δ := hsum_lt
  have ha_le_two : a ≤ 2 := by omega
  by_contra hne
  have ha1 : a = 1 := by omega
  subst a
  omega

/-- `a=2`、`c>1` 时，`R` 行次数方程和 `D<E` 给出 `c=2`、`U=5`。
这里只需事先知道 `U≤6`，它来自 `U+A=6`。 -/
theorem case3B2b_c_gt_one_arithmetic
    {δ D E U c : ℕ}
    (hδ : 0 < δ) (hδD : δ < D) (hDE : D < E)
    (hDplusE : D + E = 3 * δ)
    (hRdeg : 2 * c * D = U * δ)
    (hc : 1 < c) (hUle : U ≤ 6) : c = 2 ∧ U = 5 := by
  have hcpos : 0 < 2 * c := by omega
  have h2cD : (2 * c) * δ < (2 * c) * D :=
    Nat.mul_lt_mul_of_pos_left hδD hcpos
  have h2cU : 2 * c < U := by
    apply (Nat.mul_lt_mul_right hδ).mp
    calc
      (2 * c) * δ < (2 * c) * D := h2cD
      _ = U * δ := hRdeg
  have hc2 : c = 2 := by omega
  have h2Dlt : 2 * D < 3 * δ := by omega
  have h4Dlt : 4 * D < 6 * δ := by nlinarith
  rw [hc2] at hRdeg
  have hUlt : U < 6 := by
    apply (Nat.mul_lt_mul_right hδ).mp
    calc
      U * δ = 4 * D := hRdeg.symm
      _ < 6 * δ := h4Dlt
  have hUgt : 4 < U := by omega
  exact ⟨hc2, by omega⟩

/-- `a=2`、`c=1` 时，`2D=Uδ` 与 `δ<D<E`、`D+E=3δ` 产生 `2<U<3`。 -/
theorem case3B2b_c_eq_one_arithmetic
    {δ D E U : ℕ}
    (hδ : 0 < δ) (hδD : δ < D) (hDE : D < E)
    (hDplusE : D + E = 3 * δ)
    (hRdeg : 2 * D = U * δ) : False := by
  have h2Dgt : 2 * δ < 2 * D :=
    Nat.mul_lt_mul_of_pos_left hδD (by norm_num)
  have h2Dlt : 2 * D < 3 * δ := by omega
  have hUgt : 2 < U := by
    apply (Nat.mul_lt_mul_right hδ).mp
    calc
      2 * δ < 2 * D := h2Dgt
      _ = U * δ := hRdeg
  have hUlt : U < 3 := by
    apply (Nat.mul_lt_mul_right hδ).mp
    calc
      U * δ = 2 * D := hRdeg.symm
      _ < 3 * δ := h2Dlt
  omega

/-- `U=5` 且 `a3+a4=b3+b4=3` 时，恰好是文献的两个子情形：
`(a3,b3,a4,b4)=(2,3,1,0)` 或 `(3,2,0,1)`。 -/
theorem case3B2b_five_exponent_subcases
    {a3 b3 a4 b4 : ℕ}
    (ha : a3 + a4 = 3) (hb : b3 + b4 = 3) (hU : a3 + b3 = 5) :
    (a3 = 2 ∧ b3 = 3 ∧ a4 = 1 ∧ b4 = 0) ∨
      (a3 = 3 ∧ b3 = 2 ∧ a4 = 0 ∧ b4 = 1) := by
  have ha3 : a3 = 2 ∨ a3 = 3 := by omega
  rcases ha3 with ha3 | ha3
  · left
    exact ⟨ha3, by omega, by omega, by omega⟩
  · right
    exact ⟨ha3, by omega, by omega, by omega⟩

/-- 两个 `c>1` 子情形共有的最后次数矛盾。此时 `c=2`、`A=1`，
`S` 行次数方程与 `D+E=3δ` 给出 `4D=5δ`、`4E=7δ`，而偶数 `c4`
的导数间隙为 `2D<E`，于是 `10δ<7δ`。 -/
theorem case3B2b_subcase_degree_contradiction
    {δ D E A c4 : ℕ}
    (hδ : 0 < δ) (hDplusE : D + E = 3 * δ)
    (hc4 : c4 = 2) (hA : A = 1)
    (hSdeg : 2 * E = A * δ + c4 * D)
    (hder : c4 * D + (A - 2) * δ < E) : False := by
  rw [hc4, hA] at hSdeg hder
  have hSdeg' : 2 * E = δ + 2 * D := by simpa using hSdeg
  have hder' : 2 * D < E := by simpa using hder
  have h4D : 4 * D = 5 * δ := by nlinarith
  have h4E : 4 * E = 7 * δ := by nlinarith
  have hbad : 10 * δ < 7 * δ := by nlinarith
  nlinarith

variable {P Q R S : F2Poly} {a b c d : ℕ}
variable {hF : P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c) * S ^ (2 * d)) ≠ 0}
variable {a3 b3 a4 b4 c4 : ℕ}

/-- **3B2b：** `σ(P^{2a})=QRS`、`σ(Q^{2b})=PRS`、
`σ(R^{2c})=P^{a3}Q^{b3}`、`σ(S^{2d})=P^{a4}Q^{b4}R^{c4}`
且 `deg P=deg Q<deg R<deg S` 时不存在奇完全候选。

本定理同时覆盖 `c>1` 的 `(a3,b3)=(2,3),(3,2)` 两个子情形以及 `c=1`。 -/
theorem no_case3B2b_local_system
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
    (hE2 : geomSum Q (2 * b) = P * R * S)
    (hE3 : geomSum R (2 * c) = P ^ a3 * Q ^ b3)
    (hE4 : geomSum S (2 * d) = P ^ a4 * Q ^ b4 * R ^ c4) : False := by
  have hEqP : geomSum P (2 * a) = Q ^ 1 * R ^ 1 * S ^ 1 := by simpa using hE1
  have hEqQ : geomSum Q (2 * b) = P ^ 1 * R ^ 1 * S ^ 1 := by simpa using hE2
  have hEqR : geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S ^ 0 := by simpa using hE3
  obtain ⟨hd, _hdsum, _hd1, _hd2, _hd3⟩ := case3_d_eq_one
    hPerfect hP hPM hQ hQM hR hRM hS hSM
    hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt ha0 hb0 hc0 hd0 hEqP hEqQ hEqR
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

  have h2aδ : (2 * a) * δ = δ + D + E := by
    simpa [δ, D, E] using hdegP
  have h2bδ : (2 * b) * δ = δ + D + E := by
    simpa [δ, D, E] using hdegQ
  have h2ab : 2 * a = 2 * b := by
    apply (Nat.mul_right_cancel hδ)
    exact h2aδ.trans h2bδ.symm
  have hab : a = b := by omega

  have haForm : 2 * a = (2 * a - 1) + 1 := by omega
  have hDplusE : D + E = (2 * a - 1) * δ := by
    rw [haForm, Nat.add_mul, Nat.one_mul] at h2aδ
    omega

  have hRdeg : 2 * c * D = U * δ := by
    calc
      2 * c * D = a3 * δ + b3 * δ := by simpa [δ, D] using hdegR
      _ = U * δ := by rw [Nat.add_mul]

  rw [hd] at hdegS
  simp only [Nat.mul_one] at hdegS
  have hSdeg : 2 * E = A * δ + c4 * D := by
    calc
      2 * E = a4 * δ + b4 * δ + c4 * D := by
        simpa [δ, D, E] using hdegS
      _ = A * δ + c4 * D := by rw [← Nat.add_mul]

  have hc4 : c4 = 2 * c - 2 := by omega
  have hc4Even : Even c4 := by
    rw [hc4]
    exact ⟨c - 1, by omega⟩
  have hder : c4 * D + (A - 2) * δ < E := by
    simpa [A, δ, D, E] using case3_even_c4_derivative_gap
      hS hSM hP hQ hR hPQdeg hc4Even hEqS

  have hUplusA : U + A = 4 * a - 2 := by
    unfold U A
    omega
  have ha2 : a = 2 :=
    case3B2b_even_c4_initial_arithmetic hδ hδD hDE ha0 hDplusE hSdeg hder
  have hDplusE3 : D + E = 3 * δ := by
    simpa [ha2] using hDplusE
  have hUplusA6 : U + A = 6 := by
    rw [ha2] at hUplusA
    simpa using hUplusA
  have haPair : a3 + a4 = 3 := by omega
  have hbPair : b3 + b4 = 3 := by omega

  by_cases hc1 : c = 1
  · have hRdeg1 : 2 * D = U * δ := by
      rw [hc1] at hRdeg
      simpa using hRdeg
    exact case3B2b_c_eq_one_arithmetic hδ hδD hDE hDplusE3 hRdeg1
  · have hcgt : 1 < c := by omega
    have hUle6 : U ≤ 6 := by omega
    obtain ⟨_hc2, hU5⟩ :=
      case3B2b_c_gt_one_arithmetic hδ hδD hDE hDplusE3 hRdeg hcgt hUle6
    have hclass := case3B2b_five_exponent_subcases haPair hbPair hU5
    have hA1 : A = 1 := by
      unfold A
      rcases hclass with ⟨_, _, ha4, hb4⟩ | ⟨_, _, ha4, hb4⟩ <;> omega
    have hc42 : c4 = 2 := by omega
    exact case3B2b_subcase_degree_contradiction
      hδ hDplusE3 hc42 hA1 hSdeg hder

end

end FormalDerivativeSylvester
