import FormalDerivativeSylvester.DegreeEquations
import FormalDerivativeSylvester.TwoPrimeContradiction

/-!
# 局部二次几何和的导数次数下界

若 `1+S+S²=P^aQ^bR^c`，且 `a,b` 为奇数、`c` 为偶数，
则特征二求导只保留 `P,Q` 项。把右侧写成
`P^(a-1) Q^(b-1) R^c (P'Q+PQ')` 后，各因子的次数均非负，
于是得到论文 Lemma 2.3 类型的严格次数下界。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

/-- 三个素幂乘积在 `a,b` 奇、`c` 偶时的导数分解。 -/
theorem derivative_three_pow_of_odd_odd_even
    {P Q R : F2Poly} {a b c : ℕ} (ha : Odd a) (hb : Odd b) (hc : Even c) :
    derivative (P ^ a * Q ^ b * R ^ c) =
      P ^ (a - 1) * Q ^ (b - 1) * R ^ c *
        (derivative P * Q + P * derivative Q) := by
  have hda : derivative (P ^ a) = P ^ (a - 1) * derivative P :=
    derivative_pow_of_odd P ha
  have hdb : derivative (Q ^ b) = Q ^ (b - 1) * derivative Q :=
    derivative_pow_of_odd Q hb
  have hdc : derivative (R ^ c) = 0 := derivative_pow_of_even R hc
  rw [show P ^ a * Q ^ b * R ^ c = (P ^ a * Q ^ b) * R ^ c by ring,
    derivative_mul, derivative_mul, hda, hdb, hdc]
  obtain ⟨a0, haEq⟩ := ha
  obtain ⟨b0, hbEq⟩ := hb
  have hPa : P ^ a = P ^ (a - 1) * P := by
    rw [haEq]
    simp [pow_succ]
  have hQb : Q ^ b = Q ^ (b - 1) * Q := by
    rw [hbEq]
    simp [pow_succ]
  rw [hPa, hQb]
  ring

/-- `1+S+S²` 的导数就是 `S'`。 -/
theorem derivative_geomSum_two (S : F2Poly) :
    derivative (geomSum S 2) = derivative S := by
  have h := derivative_geomSum_two_mul S 1
  simpa [evenGeomSum] using h

/-- **导数次数下界。** `a,b` 奇、`c` 偶时，
`c deg R+(a-1)deg P+(b-1)deg Q < deg S`。 -/
theorem natDegree_lt_of_geomSum_two_eq_three_pow_odd_odd_even
    {P Q R S : F2Poly} {a b c : ℕ}
    (hS : Irreducible S) (hSM : S.Monic)
    (hP : Irreducible P) (hQ : Irreducible Q) (hR : Irreducible R)
    (ha : Odd a) (hb : Odd b) (hc : Even c)
    (hEq : geomSum S 2 = P ^ a * Q ^ b * R ^ c) :
    c * R.natDegree + (a - 1) * P.natDegree + (b - 1) * Q.natDegree <
      S.natDegree := by
  have haOdd := ha
  have hbOdd := hb
  obtain ⟨a0, haEq⟩ := ha
  obtain ⟨b0, hbEq⟩ := hb
  have haPos : 0 < a := by omega
  have hbPos : 0 < b := by omega
  have hP0 : P ≠ 0 := hP.ne_zero
  have hQ0 : Q ≠ 0 := hQ.ne_zero
  have hR0 : R ≠ 0 := hR.ne_zero
  have hPa0 : P ^ (a - 1) ≠ 0 := pow_ne_zero _ hP0
  have hQb0 : Q ^ (b - 1) ≠ 0 := pow_ne_zero _ hQ0
  have hRc0 : R ^ c ≠ 0 := pow_ne_zero _ hR0
  have hderEq := congrArg derivative hEq
  rw [derivative_geomSum_two, derivative_three_pow_of_odd_odd_even haOdd hbOdd hc] at hderEq
  let H := derivative P * Q + P * derivative Q
  let A := P ^ (a - 1) * Q ^ (b - 1) * R ^ c
  have hSder : derivative S = A * H := hderEq
  have hSder0 : derivative S ≠ 0 := derivative_ne_zero_of_irreducible hS
  have hH0 : H ≠ 0 := by
    intro hH
    rw [hSder, hH, mul_zero] at hSder0
    exact hSder0 rfl
  have hA0 : A ≠ 0 := mul_ne_zero (mul_ne_zero hPa0 hQb0) hRc0
  have hdeg : (derivative S).natDegree =
      (a - 1) * P.natDegree + (b - 1) * Q.natDegree +
        c * R.natDegree + H.natDegree := by
    rw [hSder, show A * H =
      P ^ (a - 1) * (Q ^ (b - 1) * (R ^ c * H)) by ring,
      natDegree_mul hPa0 (mul_ne_zero hQb0 (mul_ne_zero hRc0 hH0)),
      natDegree_mul hQb0 (mul_ne_zero hRc0 hH0),
      natDegree_mul hRc0 hH0,
      natDegree_pow, natDegree_pow, natDegree_pow]
    omega
  have hSpos := natDegree_pos_of_monic_irreducible hS hSM
  have hlt : (derivative S).natDegree < S.natDegree :=
    natDegree_derivative_lt (Nat.ne_of_gt hSpos)
  rw [haEq, hbEq] at hdeg ⊢
  have ha1 : 2 * a0 + 1 - 1 = 2 * a0 := by omega
  have hb1 : 2 * b0 + 1 - 1 = 2 * b0 := by omega
  rw [ha1, hb1] at hdeg ⊢
  omega

/-- 当 `deg P=deg Q` 时，化为论文形式
`c deg R+(a+b-2)deg P < deg S`。 -/
theorem natDegree_lt_paper_of_geomSum_two_eq_three_pow_odd_odd_even
    {P Q R S : F2Poly} {a b c : ℕ}
    (hS : Irreducible S) (hSM : S.Monic)
    (hP : Irreducible P) (hQ : Irreducible Q) (hR : Irreducible R)
    (ha : Odd a) (hb : Odd b) (hc : Even c)
    (hEq : geomSum S 2 = P ^ a * Q ^ b * R ^ c)
    (hPQdeg : P.natDegree = Q.natDegree) :
    c * R.natDegree + (a + b - 2) * P.natDegree < S.natDegree := by
  have haOdd := ha
  have hbOdd := hb
  obtain ⟨a0, haEq⟩ := ha
  obtain ⟨b0, hbEq⟩ := hb
  have h := natDegree_lt_of_geomSum_two_eq_three_pow_odd_odd_even
    hS hSM hP hQ hR haOdd hbOdd hc hEq
  rw [← hPQdeg] at h
  rw [haEq, hbEq] at h ⊢
  have ha1 : 2 * a0 + 1 - 1 = 2 * a0 := by omega
  have hb1 : 2 * b0 + 1 - 1 = 2 * b0 := by omega
  have hab2 : 2 * a0 + 1 + (2 * b0 + 1) - 2 = 2 * a0 + 2 * b0 := by omega
  simp only [ha1, hb1, hab2] at h ⊢
  ring_nf at h ⊢
  omega

/-- `a` 偶、`c` 奇时，`P^aR^c` 的导数只保留 `R` 项。 -/
theorem derivative_two_pow_of_even_odd
    {P R : F2Poly} {a c : ℕ} (ha : Even a) (hc : Odd c) :
    derivative (P ^ a * R ^ c) =
      P ^ a * R ^ (c - 1) * derivative R := by
  have hda : derivative (P ^ a) = 0 := derivative_pow_of_even P ha
  have hdc : derivative (R ^ c) = R ^ (c - 1) * derivative R :=
    derivative_pow_of_odd R hc
  rw [derivative_mul, hda, hdc]
  ring

/-- **Lemma 2.3(c) 的次数下界。** `a` 偶、`b=0`、`c` 奇时，
`a deg P+(c-1)deg R < deg S`。 -/
theorem natDegree_lt_of_geomSum_two_eq_two_pow_even_odd
    {P R S : F2Poly} {a c : ℕ}
    (hS : Irreducible S) (hSM : S.Monic)
    (hP : Irreducible P) (hR : Irreducible R)
    (ha : Even a) (hc : Odd c)
    (hEq : geomSum S 2 = P ^ a * R ^ c) :
    a * P.natDegree + (c - 1) * R.natDegree < S.natDegree := by
  have haEven := ha
  have hcOdd := hc
  obtain ⟨a0, haEq⟩ := ha
  obtain ⟨c0, hcEq⟩ := hc
  have hP0 : P ≠ 0 := hP.ne_zero
  have hR0 : R ≠ 0 := hR.ne_zero
  have hPa0 : P ^ a ≠ 0 := pow_ne_zero _ hP0
  have hRc0 : R ^ (c - 1) ≠ 0 := pow_ne_zero _ hR0
  have hderEq := congrArg derivative hEq
  rw [derivative_geomSum_two, derivative_two_pow_of_even_odd haEven hcOdd] at hderEq
  let H := derivative R
  let A := P ^ a * R ^ (c - 1)
  have hSder : derivative S = A * H := hderEq
  have hSder0 : derivative S ≠ 0 := derivative_ne_zero_of_irreducible hS
  have hH0 : H ≠ 0 := derivative_ne_zero_of_irreducible hR
  have hA0 : A ≠ 0 := mul_ne_zero hPa0 hRc0
  have hdeg : (derivative S).natDegree =
      a * P.natDegree + (c - 1) * R.natDegree + H.natDegree := by
    rw [hSder, show A * H = P ^ a * (R ^ (c - 1) * H) by ring,
      natDegree_mul hPa0 (mul_ne_zero hRc0 hH0),
      natDegree_mul hRc0 hH0, natDegree_pow, natDegree_pow]
    omega
  have hSpos := natDegree_pos_of_monic_irreducible hS hSM
  have hlt : (derivative S).natDegree < S.natDegree :=
    natDegree_derivative_lt (Nat.ne_of_gt hSpos)
  rw [hcEq] at hdeg ⊢
  have hc1 : 2 * c0 + 1 - 1 = 2 * c0 := by omega
  rw [hc1] at hdeg ⊢
  omega

end

end FormalDerivativeSylvester
