import FormalDerivativeSylvester.CaseThreeA14

set_option maxHeartbeats 6400000

/-!
# Case 3A13b 的排除

`b1=0, a2=1, c2=1, d3=1`，故前两行为

* `E1: σ(P^{2a})=R^{c1}S^{d1}`；
* `E2: σ(Q^{2b})=PRS^{d2}`。

与 3A14b 相比，只有 Q 行多出一个必有的 `P` 因子。P 行的次数分类仍给出
`d1+d2=1`、`c1≤1`，因而只有三个 `(c1,d1,d2)` 配置。

当 `c1=1` 时，R 位守恒给出 `c4=2c-2`，是偶数。`(d1,d2)=(0,1)`
时 P 行为 `E1=R`，直接得到 `deg R=2aδ`；`(d1,d2)=(1,0)` 时 Q 行
给出 `deg R=(2b-1)δ`，其中 `δ=deg P=deg Q`。两种情形均有
`2δ≤deg R`，于是加强的导数间隙与 S 行次数方程矛盾。

当 `c1=0` 时，次数方程迫使 `(d1,d2)=(1,0)`，即 `E1=S`、`E2=PR`。
交换 P/Q、a/b 以及相应的 R/S 指数后，这正是已经完整排除的 3A14a。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

/-- 3A13b 的 P/Q 行次数分类。

Q 行为 `2bδ=δ+D+d2E`，比 3A14b 多一个 `δ`，但 P 行及 `d1+d2=1`
所允许的三个配置不变。 -/
theorem case3A13b_exponent_classification
    {δ D E a b c1 d1 d2 : ℕ} (hδ : 0 < δ) (_ha : 0 < a)
    (hPdeg : 2 * a * δ = c1 * D + d1 * E)
    (_hQdeg : 2 * b * δ = δ + D + d2 * E)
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
      have h2a : 2 * a = 0 := by
        apply Nat.mul_right_cancel hδ
        simpa using hPdeg
      omega
    exact Or.inr (Or.inr ⟨hc11, hd10, hd21⟩)
  · have hd20 : d2 = 0 := by omega
    have hc1cases : c1 = 0 ∨ c1 = 1 := by omega
    rcases hc1cases with hc10 | hc11
    · exact Or.inl ⟨hc10, hd11, hd20⟩
    · exact Or.inr (Or.inl ⟨hc11, hd11, hd20⟩)

/-- 若 P 行或 Q 行具有 `2nδ=δ+D`，则 `δ<D` 给出 `2δ≤D`。 -/
theorem case3A13b_two_delta_le_of_row
    {δ D n : ℕ} (hδ : 0 < δ) (hn : 0 < n) (hδD : δ < D)
    (hrow : 2 * n * δ = δ + D) : 2 * δ ≤ D := by
  let k := 2 * n - 1
  have hkForm : 2 * n = k + 1 := by
    dsimp [k]
    omega
  have hD : D = k * δ := by
    rw [hkForm, Nat.add_mul, Nat.one_mul] at hrow
    omega
  have hkgt : 1 < k := by
    apply (Nat.mul_lt_mul_right hδ).mp
    rw [Nat.one_mul, ← hD]
    exact hδD
  have hk2 : 2 ≤ k := by omega
  have hmul := Nat.mul_le_mul_right δ hk2
  rw [hD]
  simpa using hmul

/-- 奇完全多项式结构只依赖于多项式本身和非零性证明；用于交换 P/Q。 -/
theorem case3A13b_oddPerfect_congr
    {F G : F2Poly} (hFG : F = G) {hF : F ≠ 0} {hG : G ≠ 0}
    (hPerfect : OddPerfectPolynomial F hF) : OddPerfectPolynomial G hG := by
  subst G
  exact hPerfect

variable {P Q R S : F2Poly} {a b c d : ℕ}
variable {hF : P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c) * S ^ (2 * d)) ≠ 0}
variable {c1 d1 d2 a3 b3 a4 b4 c4 : ℕ}

/-- **Case 3A13b 的完整排除。** -/
theorem no_case3A13b_local_system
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
    (hE2 : geomSum Q (2 * b) = P * R * S ^ d2)
    (hE3 : geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S)
    (hE4 : geomSum S (2 * d) = P ^ a4 * Q ^ b4 * R ^ c4) : False := by
  have hEqP : geomSum P (2 * a) = Q ^ 0 * R ^ c1 * S ^ d1 := by
    simpa using hE1
  have hEqQ : geomSum Q (2 * b) = P ^ 1 * R ^ 1 * S ^ d2 := by
    simpa using hE2
  have hEqR : geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S ^ 1 := by
    simpa using hE3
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
  obtain ⟨_hconsP, _hconsQ, hconsR, _hconsS⟩ :=
    four_exponent_conservation_of_local_eq
      hPerfect hP hPM hQ hQM hR hRM hS hSM
      hPQ hPR hPS hQR hQS hRS hEqP hEqQ hEqR hEqS0
  obtain ⟨hdegP, hdegQ, _hdegR, hdegS⟩ :=
    four_natDegree_equations_of_local_eq
      hP hPM hQ hQM hR hRM hS hSM hPQdeg hEqP hEqQ hEqR hEqS0
  simp only [Nat.zero_mul, Nat.one_mul, zero_add] at hdegP hdegQ
  have hδpos : 0 < P.natDegree := natDegree_pos_of_monic_irreducible hP hPM
  have hcls := case3A13b_exponent_classification
    (δ := P.natDegree) (D := R.natDegree) (E := S.natDegree)
    (a := a) (b := b) hδpos ha0 hdegP hdegQ hc1le hd1le hd2le hdsum
  let δ := P.natDegree
  let D := R.natDegree
  let E := S.natDegree
  let A := a4 + b4
  have hEqS2 : geomSum S 2 = P ^ a4 * Q ^ b4 * R ^ c4 := by
    simpa [hd] using hE4
  have hSdeg : 2 * E = A * δ + c4 * D := by
    rw [hd] at hdegS
    simp only [Nat.mul_one] at hdegS
    calc
      2 * E = 2 * S.natDegree := rfl
      _ = a4 * P.natDegree + b4 * P.natDegree + c4 * R.natDegree := hdegS
      _ = a4 * δ + b4 * δ + c4 * D := by rfl
      _ = A * δ + c4 * D := by rw [Nat.add_mul]
  have hc4_of_c1_one : c1 = 1 → c4 = 2 * c - 2 := by
    intro hc1
    omega
  have hclose : c1 = 1 → 2 * δ ≤ D → False := by
    intro hc1 hD
    have hc4 : c4 = 2 * c - 2 := hc4_of_c1_one hc1
    have hc4Even : Even c4 := by
      rw [hc4]
      exact ⟨c - 1, by omega⟩
    have hder : c4 * D + (A - 2) * δ < E := by
      simpa [δ, D, E, A] using case3_even_c4_derivative_gap
        hS hSM hP hQ hR hPQdeg hc4Even hEqS2
    exact case3A14_even_c4_arithmetic hD hRSlt hSdeg hder
  rcases hcls with ⟨hc1, hd1, hd2⟩ | ⟨hc1, hd1, hd2⟩ | ⟨hc1, hd1, hd2⟩
  · -- 唯一的 `c1=0` 配置；交换 P/Q 后为 3A14a。
    have hE1S : geomSum P (2 * a) = S := by
      rw [hE1, hc1, hd1]
      simp
    have hE2PR : geomSum Q (2 * b) = P * R := by
      rw [hE2, hd2]
      simp
    let G := Q ^ (2 * b) * (P ^ (2 * a) * R ^ (2 * c) * S ^ (2 * d))
    have hFG : P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c) * S ^ (2 * d)) = G := by
      dsimp [G]
      ring
    have hG : G ≠ 0 := by
      rw [← hFG]
      exact hF
    have hPerfectG : OddPerfectPolynomial G hG :=
      case3A13b_oddPerfect_congr hFG hPerfect
    have hE3swap : geomSum R (2 * c) = Q ^ b3 * P ^ a3 * S := by
      rw [hE3]
      ring
    have hE4swap : geomSum S (2 * d) = Q ^ b4 * P ^ a4 * R ^ c4 := by
      rw [hE4]
      ring
    exact no_case3A14a_local_system
      (P := Q) (Q := P) (a := b) (b := a) (c := c) (d := d)
      (c1 := 1) (d1 := 0) (d2 := 1)
      (a3 := b3) (b3 := a3) (a4 := b4) (b4 := a4)
      hPerfectG hQ hQM hP hPM hR hRM hS hSM
      (fun h => hPQ h.symm) hQR hQS hPR hPS hRS
      hPQdeg.symm (by rw [← hPQdeg]; exact hPRlt) hRSlt
      hb0 ha0 hc0 hd0
      (by simpa using hE2PR) (by simpa using hE1S) hE3swap hE4swap
  · -- `c1=1,d1=1,d2=0`：Q 行给出 `D=(2b-1)δ`。
    subst c1
    subst d1
    subst d2
    have hrow : 2 * b * δ = δ + D := by
      simpa [δ, D] using hdegQ
    have hD : 2 * δ ≤ D :=
      case3A13b_two_delta_le_of_row hδpos hb0 hPRlt hrow
    exact hclose rfl hD
  · -- `c1=1,d1=0,d2=1`：P 行为 `E1=R`，故 `D=2aδ`。
    subst c1
    subst d1
    subst d2
    have hD : 2 * δ ≤ D := by
      calc
        2 * δ ≤ 2 * a * δ := Nat.mul_le_mul_right δ (by omega)
        _ = D := by simpa [δ, D] using hdegP
    exact hclose rfl hD

end

end FormalDerivativeSylvester
