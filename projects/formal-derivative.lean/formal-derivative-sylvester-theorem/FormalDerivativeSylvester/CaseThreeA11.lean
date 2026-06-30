import FormalDerivativeSylvester.CaseThreeArithmetic
import FormalDerivativeSylvester.CaseThreeDerivativeGaps

set_option maxHeartbeats 6400000

/-!
# Case 3A11a/3A11b 的排除

`b1=a2=0`，且 `c2=0`（11a）或 `c2=1`（11b）。公共守恒给出
`d=1,d3=1,d1+d2=1`。随后 P/Q 行的次数方程把 `deg R`、`deg S` 写成
`Xδ`、`Yδ`，其中 `X,Y` 总是正偶数且 `X<Y`。

若 `c4>0`，S 行的一般导数下界与次数方程给出 `Y<X+2`，这与
`X<Y` 且二者均为偶数矛盾。若 `c4=0`，则 `A=a4+b4=2Y`，而导数下界
变成 `A-2<Y`，同样与 `Y>X≥2` 矛盾。因此两个子情形都不需要额外的
同余论证。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

/-- 11a 的次数分类：`c2=0` 时必有 `c1=1,d1=0,d2=1`。 -/
theorem case3A11a_exponent_classification
    {δ D E a b c1 d1 d2 : ℕ} (hδ : 0 < δ) (ha : 0 < a) (hb : 0 < b)
    (hPdeg : 2 * a * δ = c1 * D + d1 * E)
    (hQdeg : 2 * b * δ = d2 * E)
    (hc1 : c1 ≤ 1) (_hd1 : d1 ≤ 1) (hd2 : d2 ≤ 1)
    (hdsum : d1 + d2 = 1) : c1 = 1 ∧ d1 = 0 ∧ d2 = 1 := by
  have hQpos : 0 < 2 * b * δ := Nat.mul_pos (by omega) hδ
  have hd2ne : d2 ≠ 0 := by
    intro hd20
    rw [hd20, Nat.zero_mul] at hQdeg
    omega
  have hd21 : d2 = 1 := by omega
  have hd10 : d1 = 0 := by omega
  have hPpos : 0 < 2 * a * δ := by
    exact Nat.mul_pos (by omega) hδ
  have hc1ne : c1 ≠ 0 := by
    intro hc10
    rw [hc10, hd10] at hPdeg
    simp only [Nat.zero_mul, add_zero] at hPdeg
    omega
  have hc11 : c1 = 1 := by omega
  exact ⟨hc11, hd10, hd21⟩

/-- 11b 的次数分类：`(d1,d2,c1)` 只能是
`(1,0,0)`、`(1,0,1)` 或 `(0,1,1)`。 -/
theorem case3A11b_exponent_classification
    {δ a c1 d1 d2 D E : ℕ} (hδ : 0 < δ) (ha : 0 < a)
    (hPdeg : 2 * a * δ = c1 * D + d1 * E)
    (hc1 : c1 ≤ 1) (_hd1 : d1 ≤ 1) (hd2 : d2 ≤ 1)
    (hdsum : d1 + d2 = 1) :
    (d1 = 1 ∧ d2 = 0 ∧ c1 = 0) ∨
      (d1 = 1 ∧ d2 = 0 ∧ c1 = 1) ∨
      (d1 = 0 ∧ d2 = 1 ∧ c1 = 1) := by
  have hd1cases : d1 = 0 ∨ d1 = 1 := by omega
  rcases hd1cases with hd10 | hd11
  · have hd21 : d2 = 1 := by omega
    have hPpos : 0 < 2 * a * δ := Nat.mul_pos (by omega) hδ
    have hc11 : c1 = 1 := by
      by_contra hc1ne
      have hc10 : c1 = 0 := by omega
      rw [hc10, hd10] at hPdeg
      simp only [Nat.zero_mul, add_zero] at hPdeg
      omega
    exact Or.inr (Or.inr ⟨hd10, hd21, hc11⟩)
  · have hd20 : d2 = 0 := by omega
    have hc1cases : c1 = 0 ∨ c1 = 1 := by omega
    rcases hc1cases with hc10 | hc11
    · exact Or.inl ⟨hd11, hd20, hc10⟩
    · exact Or.inr (Or.inl ⟨hd11, hd20, hc11⟩)

/-- 偶数次数 `X<Y` 与 S 行导数下界的统一矛盾。 -/
theorem case3A11_even_multiples_derivative_contradiction
    {δ X Y A c4 : ℕ} (hδ : 0 < δ) (hX2 : 2 ≤ X) (hXY : X < Y)
    (hXeven : Even X) (hYeven : Even Y)
    (hSdeg : 2 * (Y * δ) = A * δ + c4 * (X * δ))
    (hder : (c4 - 1) * (X * δ) + (A - 2) * δ < Y * δ) : False := by
  by_cases hc4 : c4 = 0
  · subst c4
    simp only [Nat.zero_mul, add_zero] at hSdeg
    simp only [Nat.zero_sub, Nat.zero_mul, zero_add] at hder
    have hA : 2 * Y = A := by
      apply Nat.mul_right_cancel hδ
      simpa only [Nat.mul_assoc] using hSdeg
    have hY2 : 2 ≤ Y := by omega
    have hder' : A - 2 < Y := (Nat.mul_lt_mul_right hδ).mp hder
    rw [← hA] at hder'
    omega
  · have hc4pos : 0 < c4 := Nat.pos_of_ne_zero hc4
    have hgap : Y * δ < X * δ + 2 * δ :=
      case3_odd_c4_gap hc4pos hSdeg hder
    have hYltX2 : Y < X + 2 := by
      apply (Nat.mul_lt_mul_right hδ).mp
      calc
        Y * δ < X * δ + 2 * δ := hgap
        _ = (X + 2) * δ := by rw [Nat.add_mul]
    obtain ⟨x0, hx⟩ := hXeven
    obtain ⟨y0, hy⟩ := hYeven
    omega

/-- 11a 的次数与导数方程终结器。 -/
theorem case3A11a_even_degree_contradiction
    {δ D E a b A c4 c1 d1 d2 : ℕ}
    (hδ : 0 < δ) (ha : 0 < a) (_hb : 0 < b)
    (hDE : D < E)
    (hPdeg : 2 * a * δ = c1 * D + d1 * E)
    (hQdeg : 2 * b * δ = d2 * E)
    (hSdeg : 2 * E = A * δ + c4 * D)
    (hder : (c4 - 1) * D + (A - 2) * δ < E)
    (hc1 : c1 = 1) (hd1 : d1 = 0) (hd2 : d2 = 1) : False := by
  subst c1
  subst d1
  subst d2
  simp only [Nat.one_mul, Nat.zero_mul, add_zero] at hPdeg hQdeg
  have hD : D = (2 * a) * δ := hPdeg.symm
  have hE : E = (2 * b) * δ := hQdeg.symm
  rw [hD, hE] at hSdeg hder
  have hXY : 2 * a < 2 * b := by
    apply (Nat.mul_lt_mul_right hδ).mp
    rwa [← hD, ← hE]
  exact case3A11_even_multiples_derivative_contradiction
    hδ (by omega) hXY ⟨a, by omega⟩ ⟨b, by omega⟩ hSdeg hder

/-- 11b 三个分类的次数与导数方程终结器。 -/
theorem case3A11b_even_degree_contradiction
    {δ D E a b A c4 c1 d1 d2 : ℕ}
    (hδ : 0 < δ) (ha : 0 < a) (hb : 0 < b)
    (_hδD : δ < D) (hDE : D < E)
    (hPdeg : 2 * a * δ = c1 * D + d1 * E)
    (hQdeg : 2 * b * δ = D + d2 * E)
    (hSdeg : 2 * E = A * δ + c4 * D)
    (hder : (c4 - 1) * D + (A - 2) * δ < E)
    (hcls :
      (d1 = 1 ∧ d2 = 0 ∧ c1 = 0) ∨
        (d1 = 1 ∧ d2 = 0 ∧ c1 = 1) ∨
        (d1 = 0 ∧ d2 = 1 ∧ c1 = 1)) : False := by
  rcases hcls with ⟨hd1, hd2, hc1⟩ | ⟨hd1, hd2, hc1⟩ | ⟨hd1, hd2, hc1⟩
  · subst c1
    subst d1
    subst d2
    simp only [Nat.zero_mul, zero_add, Nat.one_mul] at hPdeg hQdeg
    have hD : D = (2 * b) * δ := hQdeg.symm
    have hE : E = (2 * a) * δ := hPdeg.symm
    rw [hD, hE] at hSdeg hder
    have hXY : 2 * b < 2 * a := by
      apply (Nat.mul_lt_mul_right hδ).mp
      rwa [← hD, ← hE]
    exact case3A11_even_multiples_derivative_contradiction
      hδ (by omega) hXY ⟨b, by omega⟩ ⟨a, by omega⟩ hSdeg hder
  · subst c1
    subst d1
    subst d2
    simp only [Nat.one_mul, Nat.zero_mul, add_zero] at hPdeg hQdeg
    have hD : D = (2 * b) * δ := hQdeg.symm
    have hEpos : 0 < E := by omega
    have hba : b < a := by
      have hlt : 2 * b * δ < 2 * a * δ := by
        calc
          2 * b * δ = D := hD.symm
          _ < D + E := Nat.lt_add_of_pos_right hEpos
          _ = 2 * a * δ := hPdeg.symm
      have hlt' : 2 * b < 2 * a := (Nat.mul_lt_mul_right hδ).mp hlt
      omega
    have h2a : 2 * a = 2 * b + 2 * (a - b) := by omega
    have hP' : 2 * b * δ + (2 * (a - b)) * δ = 2 * b * δ + E := by
      calc
        2 * b * δ + (2 * (a - b)) * δ =
            (2 * b + 2 * (a - b)) * δ := by rw [Nat.add_mul]
        _ = 2 * a * δ := by rw [h2a]
        _ = D + E := hPdeg
        _ = 2 * b * δ + E := by rw [hD]
    have hE : E = (2 * (a - b)) * δ := (Nat.add_left_cancel hP').symm
    rw [hD, hE] at hSdeg hder
    have hXY : 2 * b < 2 * (a - b) := by
      apply (Nat.mul_lt_mul_right hδ).mp
      rwa [← hD, ← hE]
    exact case3A11_even_multiples_derivative_contradiction
      hδ (by omega) hXY ⟨b, by omega⟩ ⟨a - b, by omega⟩ hSdeg hder
  · subst c1
    subst d1
    subst d2
    simp only [Nat.one_mul, Nat.zero_mul, add_zero] at hPdeg hQdeg
    have hD : D = (2 * a) * δ := hPdeg.symm
    have hEpos : 0 < E := by omega
    have hab : a < b := by
      have hlt : 2 * a * δ < 2 * b * δ := by
        calc
          2 * a * δ = D := hD.symm
          _ < D + E := Nat.lt_add_of_pos_right hEpos
          _ = 2 * b * δ := hQdeg.symm
      have hlt' : 2 * a < 2 * b := (Nat.mul_lt_mul_right hδ).mp hlt
      omega
    have h2b : 2 * b = 2 * a + 2 * (b - a) := by omega
    have hQ' : 2 * a * δ + (2 * (b - a)) * δ = 2 * a * δ + E := by
      calc
        2 * a * δ + (2 * (b - a)) * δ =
            (2 * a + 2 * (b - a)) * δ := by rw [Nat.add_mul]
        _ = 2 * b * δ := by rw [h2b]
        _ = D + E := hQdeg
        _ = 2 * a * δ + E := by rw [hD]
    have hE : E = (2 * (b - a)) * δ := (Nat.add_left_cancel hQ').symm
    rw [hD, hE] at hSdeg hder
    have hXY : 2 * a < 2 * (b - a) := by
      apply (Nat.mul_lt_mul_right hδ).mp
      rwa [← hD, ← hE]
    exact case3A11_even_multiples_derivative_contradiction
      hδ (by omega) hXY ⟨a, by omega⟩ ⟨b - a, by omega⟩ hSdeg hder

variable {P Q R S : F2Poly} {a b c d : ℕ}
variable {hF : P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c) * S ^ (2 * d)) ≠ 0}
variable {c1 d1 c2 d2 a3 b3 a4 b4 c4 : ℕ}

/-- 11a/11b 的公共主证明；`c2=0` 对应 11a，`c2=1` 对应 11b。 -/
theorem no_case3A11_c01_local_system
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
    (hc2 : c2 = 0 ∨ c2 = 1)
    (hE1 : geomSum P (2 * a) = R ^ c1 * S ^ d1)
    (hE2 : geomSum Q (2 * b) = R ^ c2 * S ^ d2)
    (hE3 : geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S)
    (hE4 : geomSum S (2 * d) = P ^ a4 * Q ^ b4 * R ^ c4) : False := by
  let δ := P.natDegree
  let D := R.natDegree
  let E := S.natDegree
  have hδ : 0 < δ := natDegree_pos_of_monic_irreducible hP hPM
  have hδD : δ < D := hPRlt
  have hDE : D < E := hRSlt
  have hEqP : geomSum P (2 * a) = Q ^ 0 * R ^ c1 * S ^ d1 := by simpa using hE1
  have hEqQ : geomSum Q (2 * b) = P ^ 0 * R ^ c2 * S ^ d2 := by simpa using hE2
  have hEqR : geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S ^ 1 := by simpa using hE3
  obtain ⟨hd, hdsum3, hd1, hd2, _hd3⟩ := case3_d_eq_one
    hPerfect hP hPM hQ hQM hR hRM hS hSM
    hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt ha0 hb0 hc0 hd0 hEqP hEqQ hEqR
  have hdsum : d1 + d2 = 1 := by omega
  have hPbound := exponent_le_one_of_geomSum_eq_three_pow_degree_le
    hP hPM hQ hQM hR hRM hS hSM hPQ hPR hPS
    hPQdeg.le hPRlt.le (hPRlt.le.trans hRSlt.le) ha0 hEqP
  have hc1 : c1 ≤ 1 := hPbound.2.1
  have hEqS0 : geomSum S (2 * d) = P ^ a4 * Q ^ b4 * R ^ c4 := hE4
  obtain ⟨_hconsP, _hconsQ, _hconsR, _hconsS⟩ := four_exponent_conservation_of_local_eq
    hPerfect hP hPM hQ hQM hR hRM hS hSM
    hPQ hPR hPS hQR hQS hRS hEqP hEqQ hEqR hEqS0
  obtain ⟨hdegP, hdegQ, _hdegR, hdegS⟩ := four_natDegree_equations_of_local_eq
    hP hPM hQ hQM hR hRM hS hSM hPQdeg hEqP hEqQ hEqR hEqS0
  simp only [Nat.zero_mul, zero_add] at hdegP hdegQ
  change 2 * a * δ = c1 * D + d1 * E at hdegP
  change 2 * b * δ = c2 * D + d2 * E at hdegQ
  have hEqS2 : geomSum S 2 = P ^ a4 * Q ^ b4 * R ^ c4 := by simpa [hd] using hE4
  have hder0 := case3_general_derivative_gap
    hS hSM hP hQ hR hPQdeg hEqS2
  change (c4 - 1) * D + ((a4 + b4) - 2) * δ < E at hder0
  have hSdeg : 2 * E = (a4 + b4) * δ + c4 * D := by
    have hdeg := hdegS
    rw [hd] at hdeg
    norm_num at hdeg
    change 2 * E = a4 * δ + b4 * δ + c4 * D at hdeg
    rw [← Nat.add_mul] at hdeg
    exact hdeg
  rcases hc2 with hc20 | hc21
  · rw [hc20, Nat.zero_mul, zero_add] at hdegQ
    have hcls := case3A11a_exponent_classification
      hδ ha0 hb0 hdegP hdegQ hc1 hd1 hd2 hdsum
    exact case3A11a_even_degree_contradiction
      hδ ha0 hb0 hDE hdegP hdegQ hSdeg hder0 hcls.1 hcls.2.1 hcls.2.2
  · rw [hc21, Nat.one_mul] at hdegQ
    have hcls := case3A11b_exponent_classification
      hδ ha0 hdegP hc1 hd1 hd2 hdsum
    exact case3A11b_even_degree_contradiction
      hδ ha0 hb0 hδD hDE hdegP hdegQ hSdeg hder0 hcls

/-- **Case 3A11a：** `b1=a2=c2=0`，且 `d3=1` 时不存在局部系统。 -/
theorem no_case3A11a_local_system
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
    (hE1 : geomSum P (2 * a) = R ^ c1 * S ^ d1)
    (hE2 : geomSum Q (2 * b) = S ^ d2)
    (hE3 : geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S)
    (hE4 : geomSum S (2 * d) = P ^ a4 * Q ^ b4 * R ^ c4) : False := by
  exact no_case3A11_c01_local_system
    (c2 := 0) hPerfect hP hPM hQ hQM hR hRM hS hSM
    hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt ha0 hb0 hc0 hd0
    (Or.inl rfl) hE1 (by simpa using hE2) hE3 hE4

/-- **Case 3A11b：** `b1=a2=0,c2=1`，且 `d3=1` 时不存在局部系统。 -/
theorem no_case3A11b_local_system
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
    (hE1 : geomSum P (2 * a) = R ^ c1 * S ^ d1)
    (hE2 : geomSum Q (2 * b) = R * S ^ d2)
    (hE3 : geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S)
    (hE4 : geomSum S (2 * d) = P ^ a4 * Q ^ b4 * R ^ c4) : False := by
  exact no_case3A11_c01_local_system
    (c2 := 1) hPerfect hP hPM hQ hQM hR hRM hS hSM
    hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt ha0 hb0 hc0 hd0
    (Or.inr rfl) hE1 (by simpa using hE2) hE3 hE4

end

end FormalDerivativeSylvester
