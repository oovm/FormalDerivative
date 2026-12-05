import FormalDerivativeSylvester.CaseThreeExponents
import FormalDerivativeSylvester.CaseThreeArithmetic
import FormalDerivativeSylvester.CaseThreeDerivativeGaps
import FormalDerivativeSylvester.Lemma24Applications
import FormalDerivativeSylvester.CaseThreeA13aFinal

set_option maxHeartbeats 6400000

/-!
# Case 3A14a/3A14b 的完整排除

`b1=1, a2=0, d3=1, d=1`，且 `c2=0`（14a）或 `c2=1`（14b）。
公共守恒仍给出 `d1+d2=1`，而 P 行的平方因子排斥给出 `c1≤1`。

14a 的 P/Q 行次数方程强制 `(c1,d1,d2)=(1,0,1)`。此外，由
`E2: σ(Q^{2b})=S` 与 Lemma 2.4 可得 `b4=0`。将 S 行次数方程和
未合并 Q 项的导数下界消元，直接与 `deg R<deg S` 矛盾；无需沿用原文的
`c>1` 与 `c=1` 分拆。

14b 的 `c1=1` 两个分支都有 `c4=2c-2` 为偶数，可用加强的导数间隙排除。
剩余 `(c1,d1,d2)=(0,1,0)` 分支标准化为
`a=b+1, c=1, a3=2b-1, b3=0, a4=3, b4=2b-1, c4=1`。
`b=1` 由模 P/Q 矛盾排除，`b>1` 交换 P/Q 后使用 3A13a 的最终导数链。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

/-- 3A14a 的 P/Q 行次数分类：只可能有 `c1=1,d1=0,d2=1`。 -/
theorem case3A14a_exponent_classification
    {δ D E a b c1 d1 d2 : ℕ} (hδ : 0 < δ) (_ha : 0 < a) (hb : 0 < b)
    (hPdeg : 2 * a * δ = δ + c1 * D + d1 * E)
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
  have hc11 : c1 = 1 := by
    by_contra hc1ne
    have hc10 : c1 = 0 := by omega
    rw [hc10, hd10] at hPdeg
    simp only [Nat.zero_mul, add_zero] at hPdeg
    have h2a : 2 * a = 1 := by
      apply Nat.mul_right_cancel hδ
      simpa using hPdeg
    omega
  exact ⟨hc11, hd10, hd21⟩

/-- 3A14b 的 P/Q 行次数分类，顺序为剩余难分支及两个 `c1=1` 分支。 -/
theorem case3A14b_exponent_classification
    {δ D E a b c1 d1 d2 : ℕ} (hδ : 0 < δ) (_ha : 0 < a)
    (hPdeg : 2 * a * δ = δ + c1 * D + d1 * E)
    (_hQdeg : 2 * b * δ = D + d2 * E)
    (hc1 : c1 ≤ 1) (_hd1 : d1 ≤ 1) (hd2 : d2 ≤ 1)
    (hdsum : d1 + d2 = 1) :
    (c1 = 0 ∧ d1 = 1 ∧ d2 = 0) ∨
      (c1 = 1 ∧ d1 = 1 ∧ d2 = 0) ∨
      (c1 = 1 ∧ d1 = 0 ∧ d2 = 1) := by
  have hd1cases : d1 = 0 ∨ d1 = 1 := by omega
  rcases hd1cases with hd10 | hd11
  · have hd21 : d2 = 1 := by omega
    have hc11 : c1 = 1 := by
      by_contra hc1ne
      have hc10 : c1 = 0 := by omega
      rw [hc10, hd10] at hPdeg
      simp only [Nat.zero_mul, add_zero] at hPdeg
      have h2a : 2 * a = 1 := by
        apply Nat.mul_right_cancel hδ
        simpa using hPdeg
      omega
    exact Or.inr (Or.inr ⟨hc11, hd10, hd21⟩)
  · have hd20 : d2 = 0 := by omega
    have hc1cases : c1 = 0 ∨ c1 = 1 := by omega
    rcases hc1cases with hc10 | hc11
    · exact Or.inl ⟨hc10, hd11, hd20⟩
    · exact Or.inr (Or.inl ⟨hc11, hd11, hd20⟩)

/-- 14a 中 `b4=0` 后的纯次数矛盾。

这里使用未把 `a4+b4` 合并的导数下界，因此 Q 项消失后保留的是
`(a4-1)δ`，而不是较弱的 `(a4-2)δ`。`c4` 与 `x` 均为奇数保证
`a4≠0`，随后消去 `a4-1`、`c4-1` 即得 `y≤x`。 -/
theorem case3A14a_derivative_arithmetic
    {δ x y c4 a4 : ℕ}
    (hδ : 0 < δ) (hxy : x < y) (hxOdd : Odd x) (hc4Odd : Odd c4)
    (hSdeg : 2 * (y * δ) = a4 * δ + c4 * (x * δ))
    (hder : (c4 - 1) * (x * δ) + (a4 - 1) * δ < y * δ) : False := by
  have hS : 2 * y = a4 + c4 * x := by
    apply Nat.mul_right_cancel hδ
    calc
      (2 * y) * δ = 2 * (y * δ) := by ring
      _ = a4 * δ + c4 * (x * δ) := hSdeg
      _ = (a4 + c4 * x) * δ := by ring
  have hder' : (c4 - 1) * x + (a4 - 1) < y := by
    apply (Nat.mul_lt_mul_right hδ).mp
    calc
      ((c4 - 1) * x + (a4 - 1)) * δ =
          (c4 - 1) * (x * δ) + (a4 - 1) * δ := by ring
      _ < y * δ := hder
  have hc4pos : 0 < c4 := by
    obtain ⟨k, hk⟩ := hc4Odd
    omega
  have ha4pos : 0 < a4 := by
    by_contra ha4
    have ha40 : a4 = 0 := by omega
    subst a4
    have hoddprod : Odd (c4 * x) := by
      obtain ⟨k, hk⟩ := hc4Odd
      obtain ⟨m, hm⟩ := hxOdd
      refine ⟨2 * k * m + k + m, ?_⟩
      rw [hk, hm]
      ring
    have hevenprod : Even (c4 * x) := ⟨y, by omega⟩
    obtain ⟨u, hu⟩ := hoddprod
    obtain ⟨v, hv⟩ := hevenprod
    omega
  let u := c4 - 1
  let v := a4 - 1
  have hc4eq : c4 = u + 1 := by omega
  have ha4eq : a4 = v + 1 := by omega
  have hTeq : u * x + v = (c4 - 1) * x + (a4 - 1) := by rfl
  rw [hc4eq, ha4eq] at hS
  ring_nf at hS
  have hder'' : u * x + v < y := by
    simpa [u, v] using hder'
  omega

/-- 偶数 `c4` 的加强间隙与 S 行次数方程的统一矛盾。 -/
theorem case3A14_even_c4_arithmetic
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
variable {c1 d1 c2 d2 a3 b3 a4 b4 c4 : ℕ}

/-- **Case 3A14a 的完整排除。** -/
theorem no_case3A14a_local_system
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
    (hE2 : geomSum Q (2 * b) = S ^ d2)
    (hE3 : geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S)
    (hE4 : geomSum S (2 * d) = P ^ a4 * Q ^ b4 * R ^ c4) : False := by
  have hEqP : geomSum P (2 * a) = Q ^ 1 * R ^ c1 * S ^ d1 := by simpa using hE1
  have hEqQ : geomSum Q (2 * b) = P ^ 0 * R ^ 0 * S ^ d2 := by simpa using hE2
  have hEqR : geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S ^ 1 := by simpa using hE3
  obtain ⟨hd, hdsum3, hd1le, hd2le, _hd3le⟩ := case3_d_eq_one
    hPerfect hP hPM hQ hQM hR hRM hS hSM
    hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt
    ha0 hb0 hc0 hd0 hEqP hEqQ hEqR
  have hPbound := exponent_le_one_of_geomSum_eq_three_pow_degree_le
    hP hPM hQ hQM hR hRM hS hSM hPQ hPR hPS
    hPQdeg.le hPRlt.le (hPRlt.le.trans hRSlt.le) ha0 hEqP
  have hc1le : c1 ≤ 1 := hPbound.2.1
  have hdsum : d1 + d2 = 1 := by omega
  have hEqS0 : geomSum S (2 * d) = P ^ a4 * Q ^ b4 * R ^ c4 := hE4
  obtain ⟨hconsP, hconsQ, hconsR, _hconsS⟩ := four_exponent_conservation_of_local_eq
    hPerfect hP hPM hQ hQM hR hRM hS hSM
    hPQ hPR hPS hQR hQS hRS hEqP hEqQ hEqR hEqS0
  obtain ⟨hdegP, hdegQ, _hdegR, hdegS⟩ := four_natDegree_equations_of_local_eq
    hP hPM hQ hQM hR hRM hS hSM hPQdeg hEqP hEqQ hEqR hEqS0
  simp only [Nat.one_mul, Nat.zero_mul, add_zero, zero_add] at hdegP hdegQ
  have hδpos : 0 < P.natDegree := natDegree_pos_of_monic_irreducible hP hPM
  have hcls := case3A14a_exponent_classification
    (δ := P.natDegree) (D := R.natDegree) (E := S.natDegree)
    (a := a) (b := b) hδpos ha0 hb0 hdegP hdegQ hc1le hd1le hd2le hdsum
  rcases hcls with ⟨hc1, hd1, hd2⟩
  subst c1
  subst d1
  subst d2
  simp only [Nat.zero_mul, Nat.one_mul, add_zero] at hdegP hdegQ
  have hEqS2 : geomSum S 2 = P ^ a4 * Q ^ b4 * R ^ c4 := by
    simpa [hd] using hE4
  have hE2S : geomSum Q (2 * b) = S := by simpa using hE2
  have hQnotS : ¬ Q ∣ geomSum S 2 := by
    intro hQdvd
    have hnot := not_dvd_sum_geomSum_pow_odd hQ (2 * b) 1
    apply hnot
    have hsum : (∑ i ∈ Finset.range (2 * 1 + 1), (geomSum Q (2 * b)) ^ i) =
        geomSum S 2 := by
      rw [hE2S]
      rfl
    rw [hsum]
    exact hQdvd
  have hb4 : b4 = 0 := by
    by_contra hb4ne
    have hb4pos : 0 < b4 := by omega
    have hQpow : Q ∣ Q ^ b4 := dvd_pow_self Q hb4ne
    have hQprod : Q ∣ P ^ a4 * Q ^ b4 * R ^ c4 := by
      have hleft : Q ∣ P ^ a4 * Q ^ b4 := hQpow.mul_left (P ^ a4)
      exact hleft.mul_right (R ^ c4)
    apply hQnotS
    rw [hEqS2]
    exact hQprod
  let δ := P.natDegree
  let x := 2 * a - 1
  let y := 2 * b
  have hδ : 0 < δ := natDegree_pos_of_monic_irreducible hP hPM
  have hxForm : 2 * a = x + 1 := by omega
  have hD : R.natDegree = x * δ := by
    have hdegP' : 2 * a * δ = δ + R.natDegree := by simpa [δ] using hdegP
    rw [hxForm, Nat.add_mul, Nat.one_mul] at hdegP'
    omega
  have hE : S.natDegree = y * δ := by
    exact hdegQ.symm
  have hxy : x < y := by
    apply (Nat.mul_lt_mul_right hδ).mp
    rwa [← hD, ← hE]
  have hxOdd : Odd x := ⟨a - 1, by omega⟩
  have hc4Odd : Odd c4 := by
    have hc4eq : c4 = 2 * c - 1 := by omega
    refine ⟨c - 1, ?_⟩
    omega
  have hSdeg : 2 * (y * δ) = a4 * δ + c4 * (x * δ) := by
    have hdegS' := hdegS
    rw [hd] at hdegS'
    simp only [Nat.mul_one] at hdegS'
    rw [hb4, Nat.zero_mul, add_zero] at hdegS'
    calc
      2 * (y * δ) = 2 * S.natDegree := by rw [hE]
      _ = a4 * P.natDegree + c4 * R.natDegree := hdegS'
      _ = a4 * δ + c4 * (x * δ) := by rw [hD]
  have hder0 := natDegree_lt_of_geomSum_two_eq_three_pow_general
    hS hSM hP hQ hR hEqS2
  rw [hb4] at hder0
  simp only [Nat.zero_sub, Nat.zero_mul, add_zero] at hder0
  have hder : (c4 - 1) * (x * δ) + (a4 - 1) * δ < y * δ := by
    simpa only [δ, hD, hE, Nat.add_comm] using hder0
  exact case3A14a_derivative_arithmetic hδ hxy hxOdd hc4Odd hSdeg hder

/-- 14b 难分支 `(c1,d1,d2)=(0,1,0)` 的纯算术标准化。

已知 `E1=QS`、`E2=R`，故 `b3=0`。奇 `c4` 的导数间隙先把
`D<E<D+2δ` 缩成相邻的偶/奇倍数，再由 R 行次数和 P 位守恒得 `c=1`。 -/
theorem case3A14b_hard_arithmetic
    {δ D E a b c a3 b3 a4 b4 c4 : ℕ}
    (hδ : 0 < δ) (hDE : D < E) (ha0 : 0 < a) (hb0 : 0 < b) (hc0 : 0 < c)
    (hPdeg : 2 * a * δ = δ + E)
    (hQdeg : 2 * b * δ = D)
    (hRdeg : 2 * c * D = a3 * δ + b3 * δ + E)
    (hSdeg : 2 * E = (a4 + b4) * δ + c4 * D)
    (hder : (c4 - 1) * D + ((a4 + b4) - 2) * δ < E)
    (hconsP : 2 * a = a3 + a4)
    (hconsQ : 2 * b = 1 + b3 + b4)
    (hconsR : 2 * c = 1 + c4)
    (hb3 : b3 = 0) :
    D = 2 * b * δ ∧ E = (2 * a - 1) * δ ∧ a = b + 1 ∧ c = 1 ∧
      a3 = 2 * b - 1 ∧ a4 = 3 ∧ b4 = 2 * b - 1 ∧ c4 = 1 := by
  have hD : D = 2 * b * δ := hQdeg.symm
  have haForm : 2 * a = (2 * a - 1) + 1 := by omega
  have hE : E = (2 * a - 1) * δ := by
    rw [haForm, Nat.add_mul, Nat.one_mul] at hPdeg
    omega
  have hc4pos : 0 < c4 := by omega
  have hgap : E < D + 2 * δ := case3_odd_c4_gap hc4pos hSdeg hder
  have hsucc : 2 * a - 1 = 2 * b + 1 :=
    eq_succ_of_multiple_degree_gap hδ hD hE hDE hgap
  have hab : a = b + 1 := by omega
  have hxpos : 0 < 2 * b := by omega
  have hRcancel : 2 * c * (2 * b) = a3 + (2 * a - 1) := by
    apply Nat.mul_right_cancel hδ
    calc
      (2 * c * (2 * b)) * δ = 2 * c * D := by rw [hD]; ring
      _ = a3 * δ + b3 * δ + E := hRdeg
      _ = (a3 + b3 + (2 * a - 1)) * δ := by rw [hE]; ring
      _ = (a3 + (2 * a - 1)) * δ := by rw [hb3]; ring
  have hPsum : a3 + a4 = 2 * b + 2 := by omega
  have hRlinear : 2 * c * (2 * b) = a3 + (2 * b + 1) := by omega
  have hc : c = 1 := by
    by_contra hcne
    have hc2 : 2 ≤ c := by omega
    have hxge : 2 ≤ 2 * b := by omega
    nlinarith [Nat.zero_le a4]
  have ha3succ : a3 + 1 = 2 * b := by
    rw [hc] at hRlinear
    omega
  have ha3 : a3 = 2 * b - 1 := by omega
  have ha4 : a4 = 3 := by
    rw [ha3] at hPsum
    omega
  have hb4 : b4 = 2 * b - 1 := by
    have hb4succ : b4 + 1 = 2 * b := by omega
    omega
  have hc4 : c4 = 1 := by
    rw [hc] at hconsR
    omega
  exact ⟨hD, hE, hab, hc, ha3, ha4, hb4, hc4⟩

/-- 14b 难分支在 `b=1` 时的局部方程终结器。

交换 P/Q 后，这正是 `no_case3A13a_a_one_of_local_eq` 的系统。 -/
theorem no_case3A14b_hard_b_one_of_local_eq
    {P Q R S : F2Poly}
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hPQdeg : P.natDegree = Q.natDegree)
    (hP0 : eval 0 P = 1) (hQ0 : eval 0 Q = 1)
    (hE1 : geomSum P 4 = Q * S)
    (hE2 : geomSum Q 2 = R)
    (hE3 : geomSum R 2 = P * S)
    (hE4 : geomSum S 2 = P ^ 3 * Q * R) : False := by
  apply no_case3A13a_a_one_of_local_eq
    (P := Q) (Q := P) hQ hQM hP hPM hPQdeg.symm hQ0 hP0
    hE2 hE1 hE3
  rw [show Q * P ^ 3 * R = P ^ 3 * Q * R by ring]
  exact hE4

variable {c1 d1 c2 d2 a3 b3 a4 b4 c4 : ℕ}

/-- 14b 中 `c1=1` 的两个次数分支：`c4=2c-2` 为偶数，统一排除。 -/
theorem no_case3A14b_c1_one_local_system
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
    (hE1 : geomSum P (2 * a) = Q * R * S ^ d1)
    (hE2 : geomSum Q (2 * b) = R * S ^ d2)
    (hE3 : geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S)
    (hE4 : geomSum S (2 * d) = P ^ a4 * Q ^ b4 * R ^ c4) : False := by
  have hEqP : geomSum P (2 * a) = Q ^ 1 * R ^ 1 * S ^ d1 := by simpa using hE1
  have hEqQ : geomSum Q (2 * b) = P ^ 0 * R ^ 1 * S ^ d2 := by simpa using hE2
  have hEqR : geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S ^ 1 := by simpa using hE3
  obtain ⟨hd, _hdsum3, _hd1le, _hd2le, _hd3le⟩ := case3_d_eq_one
    hPerfect hP hPM hQ hQM hR hRM hS hSM
    hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt
    ha0 hb0 hc0 hd0 hEqP hEqQ hEqR
  have hEqS0 : geomSum S (2 * d) = P ^ a4 * Q ^ b4 * R ^ c4 := hE4
  obtain ⟨_hconsP, _hconsQ, hconsR, _hconsS⟩ := four_exponent_conservation_of_local_eq
    hPerfect hP hPM hQ hQM hR hRM hS hSM
    hPQ hPR hPS hQR hQS hRS hEqP hEqQ hEqR hEqS0
  obtain ⟨hdegP, hdegQ, _hdegR, hdegS⟩ := four_natDegree_equations_of_local_eq
    hP hPM hQ hQM hR hRM hS hSM hPQdeg hEqP hEqQ hEqR hEqS0
  have hc4 : c4 = 2 * c - 2 := by omega
  have hc4Even : Even c4 := by
    rw [hc4]
    exact ⟨c - 1, by omega⟩
  have hEqS2 : geomSum S 2 = P ^ a4 * Q ^ b4 * R ^ c4 := by
    simpa [hd] using hE4
  let δ := P.natDegree
  let D := R.natDegree
  let E := S.natDegree
  let A := a4 + b4
  have hδ : 0 < δ := natDegree_pos_of_monic_irreducible hP hPM
  have hD : 2 * δ ≤ D := by
    have hd1cases : d1 = 0 ∨ d1 = 1 := by omega
    rcases hd1cases with hd10 | hd11
    · have hd20 : d2 = 0 ∨ d2 = 1 := by omega
      have hPpos : 0 < E := by omega
      have haForm : 2 * a = (2 * a - 1) + 1 := by omega
      have hDform : D = (2 * a - 1) * δ := by
        rw [hd10, Nat.zero_mul, add_zero] at hdegP
        have haeq : 2 * a = (2 * a - 1) + 1 := by omega
        rw [haeq, Nat.add_mul, Nat.one_mul, Nat.one_mul] at hdegP
        have hdegP' : δ + (2 * a - 1) * δ = δ + D := by
          simpa only [δ, D, Nat.one_mul, Nat.add_comm] using hdegP
        omega
      have hXgt1 : 1 < 2 * a - 1 := by
        apply (Nat.mul_lt_mul_right hδ).mp
        rw [Nat.one_mul, ← hDform]
        exact hPRlt
      rw [hDform]
      have hX2 : 2 ≤ 2 * a - 1 := by omega
      have hmul := Nat.mul_le_mul_right δ hX2
      simpa using hmul
    · have hd20 : d2 = 0 := by omega
      rw [hd20] at hdegQ
      simp only [Nat.zero_mul, Nat.one_mul, zero_add, add_zero] at hdegQ
      have hDform : D = 2 * b * δ := by simpa [D, δ] using hdegQ.symm
      rw [hDform]
      have hmul := Nat.mul_le_mul_right δ (show 2 ≤ 2 * b by omega)
      simpa using hmul
  have hder : c4 * D + (A - 2) * δ < E := by
    simpa [D, E, A, δ] using case3_even_c4_derivative_gap
      hS hSM hP hQ hR hPQdeg hc4Even hEqS2
  have hSdeg : 2 * E = A * δ + c4 * D := by
    rw [hd] at hdegS
    simp only [Nat.mul_one] at hdegS
    change 2 * S.natDegree = a4 * P.natDegree + b4 * P.natDegree + c4 * R.natDegree at hdegS
    rw [← Nat.add_mul] at hdegS
    simpa [D, E, A, δ] using hdegS
  exact case3A14_even_c4_arithmetic hD hRSlt hSdeg hder

/-- 14b 难分支的完整指数标准化；`b>1` 是尚未闭合的唯一剩余情形。 -/
theorem case3A14b_hard_normalization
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
    (hE2 : geomSum Q (2 * b) = R)
    (hE3 : geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S)
    (hE4 : geomSum S (2 * d) = P ^ a4 * Q ^ b4 * R ^ c4) :
    d = 1 ∧ a = b + 1 ∧ c = 1 ∧ a3 = 2 * b - 1 ∧ b3 = 0 ∧
      a4 = 3 ∧ b4 = 2 * b - 1 ∧ c4 = 1 := by
  have hEqP : geomSum P (2 * a) = Q ^ 1 * R ^ 0 * S ^ 1 := by simpa using hE1
  have hEqQ : geomSum Q (2 * b) = P ^ 0 * R ^ 1 * S ^ 0 := by simpa using hE2
  have hEqR : geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S ^ 1 := by simpa using hE3
  obtain ⟨hd, _hdsum3, _hd1le, _hd2le, _hd3le⟩ := case3_d_eq_one
    hPerfect hP hPM hQ hQM hR hRM hS hSM
    hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt
    ha0 hb0 hc0 hd0 hEqP hEqQ hEqR
  have hEqS0 : geomSum S (2 * d) = P ^ a4 * Q ^ b4 * R ^ c4 := hE4
  obtain ⟨hconsP, hconsQ, hconsR, _hconsS⟩ := four_exponent_conservation_of_local_eq
    hPerfect hP hPM hQ hQM hR hRM hS hSM
    hPQ hPR hPS hQR hQS hRS hEqP hEqQ hEqR hEqS0
  obtain ⟨hdegP, hdegQ, hdegR, hdegS⟩ := four_natDegree_equations_of_local_eq
    hP hPM hQ hQM hR hRM hS hSM hPQdeg hEqP hEqQ hEqR hEqS0
  simp only [Nat.one_mul, Nat.zero_mul, zero_add, add_zero] at hdegP hdegQ
  have hb3 : b3 = 0 := b3_eq_zero_of_geomSum_Q_eq_R hQ hb0 hE2 hEqR
  simp only [Nat.zero_add] at hconsP hconsQ
  have hEqS2 : geomSum S 2 = P ^ a4 * Q ^ b4 * R ^ c4 := by
    simpa [hd] using hE4
  let δ := P.natDegree
  let D := R.natDegree
  let E := S.natDegree
  let A := a4 + b4
  have hδ : 0 < δ := natDegree_pos_of_monic_irreducible hP hPM
  have hRdeg : 2 * c * D = a3 * δ + b3 * δ + E := by
    simpa [D, E, δ] using hdegR
  have hSdeg : 2 * E = A * δ + c4 * D := by
    rw [hd] at hdegS
    simp only [Nat.mul_one] at hdegS
    change 2 * S.natDegree = a4 * P.natDegree + b4 * P.natDegree + c4 * R.natDegree at hdegS
    rw [← Nat.add_mul] at hdegS
    simpa [D, E, A, δ] using hdegS
  have hder : (c4 - 1) * D + (A - 2) * δ < E := by
    simpa [D, E, A, δ] using case3_general_derivative_gap
      hS hSM hP hQ hR hPQdeg hEqS2
  obtain ⟨_hD, _hE, hab, hc, ha3, ha4, hb4, hc4⟩ :=
    case3A14b_hard_arithmetic hδ hRSlt ha0 hb0 hc0 hdegP hdegQ hRdeg hSdeg hder
      hconsP hconsQ hconsR hb3
  exact ⟨hd, hab, hc, ha3, hb3, ha4, hb4, hc4⟩

/-- 14b 难分支在 `b=1` 时由模 P/Q 的旧同余论证排除。 -/
theorem no_case3A14b_hard_b_one_local_system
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
    (hb : b = 1)
    (hE1 : geomSum P (2 * a) = Q * S)
    (hE2 : geomSum Q (2 * b) = R)
    (hE3 : geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S)
    (hE4 : geomSum S (2 * d) = P ^ a4 * Q ^ b4 * R ^ c4) : False := by
  have hQdvdF : Q ∣ P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c) * S ^ (2 * d)) := by
    have hQpow : Q ∣ Q ^ (2 * b) := dvd_pow_self Q (by omega)
    have hQall : Q ∣ Q ^ (2 * b) * R ^ (2 * c) * S ^ (2 * d) := by
      have hQR : Q ∣ Q ^ (2 * b) * R ^ (2 * c) := hQpow.mul_right (R ^ (2 * c))
      exact hQR.mul_right (S ^ (2 * d))
    exact hQall.mul_left (P ^ (2 * a))
  have hPdvdF : P ∣ P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c) * S ^ (2 * d)) := by
    have hPpow : P ∣ P ^ (2 * a) := dvd_pow_self P (by omega)
    exact hPpow.mul_right (Q ^ (2 * b) * R ^ (2 * c) * S ^ (2 * d))
  have hP0 := eval_zero_eq_one_of_dvd_odd hPerfect.odd hPdvdF
  have hQ0 := eval_zero_eq_one_of_dvd_odd hPerfect.odd hQdvdF
  obtain ⟨hd, ha, hc, ha3, hb3, ha4, hb4, hc4⟩ :=
    case3A14b_hard_normalization hPerfect hP hPM hQ hQM hR hRM hS hSM
      hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt
      ha0 hb0 hc0 hd0 hE1 hE2 hE3 hE4
  have ha2 : a = 2 := by omega
  have hE1' : geomSum P 4 = Q * S := by
    rw [ha2] at hE1
    norm_num at hE1
    exact hE1
  have hE2' : geomSum Q 2 = R := by
    have hb2 : 2 * b = 2 := by omega
    rw [hb2] at hE2
    exact hE2
  have hE3' : geomSum R 2 = P * S := by
    have hc2 : 2 * c = 2 := by omega
    rw [hc2, ha3, hb3] at hE3
    have hpow : 2 * b - 1 = 1 := by omega
    rw [hpow, pow_one, pow_zero] at hE3
    simpa only [mul_one, one_mul] using hE3
  have hE4' : geomSum S 2 = P ^ 3 * Q * R := by
    rw [hd, ha4, hb4, hc4] at hE4
    have hpow : 2 * b - 1 = 1 := by omega
    rw [hpow, pow_one, pow_one] at hE4
    exact hE4
  exact no_case3A14b_hard_b_one_of_local_eq hP hPM hQ hQM hPQdeg hP0 hQ0
    hE1' hE2' hE3' hE4'

/-- 14b 唯一剩余的 `c1=0,d1=1,d2=0` 分支。

`b=1` 走模 P/Q 矛盾；`b>1` 交换 P/Q 后直接使用 3A13a 的最终导数链。 -/
theorem no_case3A14b_hard_local_system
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
    (hE2 : geomSum Q (2 * b) = R)
    (hE3 : geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S)
    (hE4 : geomSum S (2 * d) = P ^ a4 * Q ^ b4 * R ^ c4) : False := by
  by_cases hb : 1 < b
  · have hQdvdF : Q ∣ P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c) * S ^ (2 * d)) := by
      have hQpow : Q ∣ Q ^ (2 * b) := dvd_pow_self Q (by omega)
      have hQall : Q ∣ Q ^ (2 * b) * R ^ (2 * c) * S ^ (2 * d) := by
        have hQR : Q ∣ Q ^ (2 * b) * R ^ (2 * c) := hQpow.mul_right (R ^ (2 * c))
        exact hQR.mul_right (S ^ (2 * d))
      exact hQall.mul_left (P ^ (2 * a))
    have hPdvdF : P ∣ P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c) * S ^ (2 * d)) := by
      have hPpow : P ∣ P ^ (2 * a) := dvd_pow_self P (by omega)
      exact hPpow.mul_right (Q ^ (2 * b) * R ^ (2 * c) * S ^ (2 * d))
    have hP0 := eval_zero_eq_one_of_dvd_odd hPerfect.odd hPdvdF
    have hQ0 := eval_zero_eq_one_of_dvd_odd hPerfect.odd hQdvdF
    obtain ⟨_hd, _ha, hc, ha3, hb3, _ha4, _hb4, _hc4⟩ :=
      case3A14b_hard_normalization hPerfect hP hPM hQ hQM hR hRM hS hSM
        hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt
        ha0 hb0 hc0 hd0 hE1 hE2 hE3 hE4
    have hE3' : geomSum R 2 = P ^ (2 * b - 1) * S := by
      have hc2 : 2 * c = 2 := by omega
      rw [hc2, ha3, hb3] at hE3
      simpa using hE3
    exact no_case3A13a_a_gt_one_of_local_eq
      (P := Q) (Q := P) (S := S) (a := b)
      hQ hQM hP hPM hS hSM (fun h => hPQ h.symm) hPS hPQdeg.symm hQ0 hP0 hb hE2 hE3'
  · have hb1 : b = 1 := by omega
    exact no_case3A14b_hard_b_one_local_system
      hPerfect hP hPM hQ hQM hR hRM hS hSM
      hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt
      ha0 hb0 hc0 hd0 hb1 hE1 hE2 hE3 hE4

/-- **Case 3A14b 的完整排除。** -/
theorem no_case3A14b_local_system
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
    (hE2 : geomSum Q (2 * b) = R * S ^ d2)
    (hE3 : geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S)
    (hE4 : geomSum S (2 * d) = P ^ a4 * Q ^ b4 * R ^ c4) : False := by
  have hEqP : geomSum P (2 * a) = Q ^ 1 * R ^ c1 * S ^ d1 := by simpa using hE1
  have hEqQ : geomSum Q (2 * b) = P ^ 0 * R ^ 1 * S ^ d2 := by simpa using hE2
  have hEqR : geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S ^ 1 := by simpa using hE3
  obtain ⟨_hd, hdsum3, hd1le, hd2le, _hd3le⟩ := case3_d_eq_one
    hPerfect hP hPM hQ hQM hR hRM hS hSM
    hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt
    ha0 hb0 hc0 hd0 hEqP hEqQ hEqR
  have hPbound := exponent_le_one_of_geomSum_eq_three_pow_degree_le
    hP hPM hQ hQM hR hRM hS hSM hPQ hPR hPS
    hPQdeg.le hPRlt.le (hPRlt.le.trans hRSlt.le) ha0 hEqP
  have hc1le : c1 ≤ 1 := hPbound.2.1
  have hdsum : d1 + d2 = 1 := by omega
  obtain ⟨hdegP, hdegQ, _hdegR, _hdegS⟩ := four_natDegree_equations_of_local_eq
    hP hPM hQ hQM hR hRM hS hSM hPQdeg hEqP hEqQ hEqR hE4
  simp only [Nat.one_mul, Nat.zero_mul, zero_add] at hdegP hdegQ
  have hδpos : 0 < P.natDegree := natDegree_pos_of_monic_irreducible hP hPM
  have hcls := case3A14b_exponent_classification
    (δ := P.natDegree) (D := R.natDegree) (E := S.natDegree)
    (a := a) (b := b) hδpos ha0 hdegP hdegQ hc1le hd1le hd2le hdsum
  rcases hcls with ⟨hc1, hd1, hd2⟩ | ⟨hc1, hd1, hd2⟩ | ⟨hc1, hd1, hd2⟩
  · have hE1' : geomSum P (2 * a) = Q * S := by
      rw [hE1, hc1, hd1]
      simp
    have hE2' : geomSum Q (2 * b) = R := by
      rw [hE2, hd2]
      simp
    exact no_case3A14b_hard_local_system
      hPerfect hP hPM hQ hQM hR hRM hS hSM
      hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt
      ha0 hb0 hc0 hd0 hE1' hE2' hE3 hE4
  · have hE1' : geomSum P (2 * a) = Q * R * S ^ 1 := by
      rw [hE1, hc1, hd1]
      simp
    have hE2' : geomSum Q (2 * b) = R * S ^ 0 := by
      rw [hE2, hd2]
    exact no_case3A14b_c1_one_local_system (d1 := 1) (d2 := 0)
      hPerfect hP hPM hQ hQM hR hRM hS hSM
      hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt
      ha0 hb0 hc0 hd0 hE1' hE2' hE3 hE4
  · have hE1' : geomSum P (2 * a) = Q * R * S ^ 0 := by
      rw [hE1, hc1, hd1]
      simp
    have hE2' : geomSum Q (2 * b) = R * S ^ 1 := by
      rw [hE2, hd2]
    exact no_case3A14b_c1_one_local_system (d1 := 0) (d2 := 1)
      hPerfect hP hPM hQ hQM hR hRM hS hSM
      hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt
      ha0 hb0 hc0 hd0 hE1' hE2' hE3 hE4

end

end FormalDerivativeSylvester
