import FormalDerivative.Algebra.FunctionFieldWronskianMultiplicity
import Mathlib.RingTheory.Polynomial.Radical
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-!
# 多项式 Mason–Stothers 定理（经典形式）

设 `A, B, C ∈ F[X]` 两两互素、非零，`A + B = C`，且 Wronskian
`W = A'·B − A·B' ≠ 0`。则

`max(deg A, deg B, deg C) + 1 ≤ deg (rad (A·B·C))`，

其中 `rad` 是 `EuclideanDomain.radical`（不同不可约因子之积），即 `deg rad` 是
`ABC` 的不同根个数。证明分三步：

1. `divRadical (A·B·C) ∣ W`：逐素因子验证
   `mult_p(divRadical ABC) ≤ mult_p ABC − 1 = (max + min){mult_p} − 1 ≤ mult_p W`
   （两两互素保证每个 `p` 只整除三者之一；重数下界来自
   `polynomial_multiplicity_wronskian_ge_sub_one`）；
2. 取次数：`deg(ABC) ≤ deg(rad ABC) + deg W`；
3. 三种配对给出 `deg W + 1 ≤ deg X + deg Y`，于是由
   `deg(A)+deg(B)+deg(C) − deg rad ≤ deg W` 逐项解出
   `deg A, deg B, deg C ≤ deg rad − 1`。
-/

namespace FormalDerivative

open Polynomial EuclideanDomain

noncomputable section

set_option maxHeartbeats 2000000

variable {F : Type*} [Field F] [DecidableEq F]

/-- 若素元 `p` 整除 `X`，则 `divRadical X · p ∣ X`。 -/
theorem divRadical_mul_prime_dvd {X : Polynomial F} (hX : X ≠ 0) {p : Polynomial F}
    (hp : Prime p) (hpdvd : p ∣ X) :
    EuclideanDomain.divRadical X * p ∣ X := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hpr : p ∣ UniqueFactorizationMonoid.radical X :=
    (UniqueFactorizationMonoid.dvd_radical_iff_of_irreducible hp.irreducible hX).mpr hpdvd
  obtain ⟨r, hr⟩ := hpr
  refine ⟨r, ?_⟩
  conv_lhs => rw [← EuclideanDomain.radical_mul_divRadical (a := X)]
  rw [hr]
  ring

/-- `divRadical` 的重数比原元素少至少一（`p ∣ X` 时）。 -/
theorem multiplicity_divRadical_add_one_le {X : Polynomial F} (hX : X ≠ 0)
    {p : Polynomial F} (hp : Prime p) (hpdvd : p ∣ X) :
    multiplicity p (EuclideanDomain.divRadical X) + 1 ≤ multiplicity p X := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hdiv0 : EuclideanDomain.divRadical X ≠ 0 := EuclideanDomain.divRadical_ne_zero hX
  have hdvd : EuclideanDomain.divRadical X * p ∣ X := divRadical_mul_prime_dvd hX hp hpdvd
  have hfinX : FiniteMultiplicity p X := FiniteMultiplicity.of_prime_left hp hX
  have hfin : FiniteMultiplicity p (EuclideanDomain.divRadical X * p) :=
    FiniteMultiplicity.of_prime_left hp (mul_ne_zero hdiv0 hp0)
  have hpow : p ^ multiplicity p (EuclideanDomain.divRadical X * p) ∣ X :=
    dvd_trans (pow_multiplicity_dvd p _) hdvd
  have hle : multiplicity p (EuclideanDomain.divRadical X * p) ≤ multiplicity p X :=
    (FiniteMultiplicity.pow_dvd_iff_le_multiplicity hfinX).mp hpow
  rw [multiplicity_mul hp hfin,
    multiplicity_self (FiniteMultiplicity.of_prime_left hp hp0)] at hle
  omega

/-- **重数层面的关键引理**：`divRadical (ABC)` 的重数不超过 Wronskian 的重数。 -/
theorem multiplicity_divRadical_le_multiplicity_wronskian {A B C : Polynomial F}
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (h : A + B = C)
    (hAB : IsCoprime A B) (hAC : IsCoprime A C) (hBC : IsCoprime B C)
    (hW : Polynomial.derivative A * B - A * Polynomial.derivative B ≠ 0)
    {p : Polynomial F} (hp : Prime p) :
    multiplicity p (EuclideanDomain.divRadical (A * B * C)) ≤
      multiplicity p (Polynomial.derivative A * B - A * Polynomial.derivative B) := by
  have hX : A * B * C ≠ 0 := mul_ne_zero (mul_ne_zero hA hB) hC
  have hAB0 : A * B ≠ 0 := mul_ne_zero hA hB
  have hW' : Polynomial.derivative A * B - A * Polynomial.derivative B ≠ 0 := hW
  -- 重数下界（ℕ 形式）
  have hbound : max (multiplicity p A) (max (multiplicity p B) (multiplicity p C)) +
      min (multiplicity p A) (min (multiplicity p B) (multiplicity p C)) ≤
      multiplicity p (Polynomial.derivative A * B - A * Polynomial.derivative B) + 1 := by
    have := polynomial_multiplicity_wronskian_ge_sub_one hp.irreducible h hW' hC
    omega
  -- 乘积的重数
  have hfinAB : FiniteMultiplicity p (A * B) := FiniteMultiplicity.of_prime_left hp hAB0
  have hfinX : FiniteMultiplicity p (A * B * C) :=
    FiniteMultiplicity.of_prime_left hp (mul_ne_zero hAB0 hC)
  have hmulX : multiplicity p (A * B * C) =
      multiplicity p A + multiplicity p B + multiplicity p C := by
    rw [multiplicity_mul hp hfinX, multiplicity_mul hp hfinAB]
  by_cases hpdvd : p ∣ A * B * C
  · have hle := multiplicity_divRadical_add_one_le hX hp hpdvd
    rw [hmulX] at hle
    have hcases : p ∣ A ∨ p ∣ B ∨ p ∣ C := by
      rcases hp.dvd_or_dvd hpdvd with h1 | h1
      · rcases hp.dvd_or_dvd h1 with h2 | h2
        · exact Or.inl h2
        · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h1)
    rcases hcases with hpa | hpb | hpc
    · have hB0 : multiplicity p B = 0 :=
        multiplicity_eq_zero_of_not_dvd (fun hh => hp.not_isUnit (hAB.isUnit_of_dvd' hpa hh))
      have hC0 : multiplicity p C = 0 :=
        multiplicity_eq_zero_of_not_dvd (fun hh => hp.not_isUnit (hAC.isUnit_of_dvd' hpa hh))
      have hk : multiplicity p A ≤
          multiplicity p (Polynomial.derivative A * B - A * Polynomial.derivative B) + 1 := by
        rw [hB0, hC0] at hbound
        simpa using hbound
      have hXk : multiplicity p (A * B * C) = multiplicity p A := by
        rw [hmulX, hB0, hC0]
        ring
      omega
    · have hA0 : multiplicity p A = 0 :=
        multiplicity_eq_zero_of_not_dvd (fun hh => hp.not_isUnit (hAB.isUnit_of_dvd' hh hpb))
      have hC0 : multiplicity p C = 0 :=
        multiplicity_eq_zero_of_not_dvd (fun hh => hp.not_isUnit (hBC.isUnit_of_dvd' hpb hh))
      have hk : multiplicity p B ≤
          multiplicity p (Polynomial.derivative A * B - A * Polynomial.derivative B) + 1 := by
        rw [hA0, hC0] at hbound
        simpa using hbound
      have hXk : multiplicity p (A * B * C) = multiplicity p B := by
        rw [hmulX, hA0, hC0]
        ring
      omega
    · have hA0 : multiplicity p A = 0 :=
        multiplicity_eq_zero_of_not_dvd (fun hh => hp.not_isUnit (hAC.isUnit_of_dvd' hh hpc))
      have hB0 : multiplicity p B = 0 :=
        multiplicity_eq_zero_of_not_dvd (fun hh => hp.not_isUnit (hBC.isUnit_of_dvd' hh hpc))
      have hk : multiplicity p C ≤
          multiplicity p (Polynomial.derivative A * B - A * Polynomial.derivative B) + 1 := by
        rw [hA0, hB0] at hbound
        simpa using hbound
      have hXk : multiplicity p (A * B * C) = multiplicity p C := by
        rw [hmulX, hA0, hB0]
        ring
      omega
  · have hzero : multiplicity p (EuclideanDomain.divRadical (A * B * C)) = 0 := by
      apply multiplicity_eq_zero_of_not_dvd
      intro hh
      exact hpdvd (dvd_trans hh (EuclideanDomain.divRadical_dvd_self _))
    rw [hzero]
    exact Nat.zero_le _

/-- `divRadical (A·B·C)` 整除 Wronskian。 -/
theorem divRadical_dvd_wronskian {A B C : Polynomial F}
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (h : A + B = C)
    (hAB : IsCoprime A B) (hAC : IsCoprime A C) (hBC : IsCoprime B C)
    (hW : Polynomial.derivative A * B - A * Polynomial.derivative B ≠ 0) :
    EuclideanDomain.divRadical (A * B * C) ∣
      Polynomial.derivative A * B - A * Polynomial.derivative B := by
  have hX : A * B * C ≠ 0 := mul_ne_zero (mul_ne_zero hA hB) hC
  have hdiv0 : EuclideanDomain.divRadical (A * B * C) ≠ 0 :=
    EuclideanDomain.divRadical_ne_zero hX
  refine (UniqueFactorizationMonoid.dvd_iff_multiplicity_le hdiv0 hW).mpr ?_
  intro p hp
  exact multiplicity_divRadical_le_multiplicity_wronskian hA hB hC h hAB hAC hBC hW hp

/-- **次数层面的关键不等式**：`deg(ABC) ≤ deg(rad ABC) + deg W`。 -/
theorem natDegree_mul_le_radical_add_wronskian {A B C : Polynomial F}
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (h : A + B = C)
    (hAB : IsCoprime A B) (hAC : IsCoprime A C) (hBC : IsCoprime B C)
    (hW : Polynomial.derivative A * B - A * Polynomial.derivative B ≠ 0) :
    (A * B * C).natDegree ≤
      (UniqueFactorizationMonoid.radical (A * B * C)).natDegree +
        (Polynomial.derivative A * B - A * Polynomial.derivative B).natDegree := by
  have hX : A * B * C ≠ 0 := mul_ne_zero (mul_ne_zero hA hB) hC
  have hdivdvd := divRadical_dvd_wronskian hA hB hC h hAB hAC hBC hW
  have h1 : (EuclideanDomain.divRadical (A * B * C)).natDegree ≤
      (Polynomial.derivative A * B - A * Polynomial.derivative B).natDegree :=
    Polynomial.natDegree_le_of_dvd hdivdvd hW
  have h2 : (UniqueFactorizationMonoid.radical (A * B * C)).natDegree +
      (EuclideanDomain.divRadical (A * B * C)).natDegree = (A * B * C).natDegree := by
    rw [← Polynomial.natDegree_mul (UniqueFactorizationMonoid.radical_ne_zero)
      (EuclideanDomain.divRadical_ne_zero hX),
      EuclideanDomain.radical_mul_divRadical]
  omega

/-- Wronskian 的三次配对给出三条次数上界。 -/
theorem natDegree_wronskian_add_one_le_pair {A B C : Polynomial F}
    (h : A + B = C) (hW : Polynomial.derivative A * B - A * Polynomial.derivative B ≠ 0)
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) :
    (Polynomial.derivative A * B - A * Polynomial.derivative B).natDegree + 1 ≤
        A.natDegree + B.natDegree ∧
      (Polynomial.derivative A * B - A * Polynomial.derivative B).natDegree + 1 ≤
        A.natDegree + C.natDegree ∧
      (Polynomial.derivative A * B - A * Polynomial.derivative B).natDegree + 1 ≤
        B.natDegree + C.natDegree := by
  have hneg : Polynomial.wronskian A B = -(Polynomial.derivative A * B -
      A * Polynomial.derivative B) := by
    rw [Polynomial.wronskian]
    ring
  have hwAB : Polynomial.wronskian A B ≠ 0 := by
    rw [hneg]
    exact neg_ne_zero.mpr hW
  have hdegAB := polynomial_natDegree_wronskian_lt_add hwAB
  rw [hneg, Polynomial.natDegree_neg] at hdegAB
  have h1 : (Polynomial.derivative A * B - A * Polynomial.derivative B).natDegree + 1 ≤
      A.natDegree + B.natDegree := hdegAB
  -- 配对 `(A, C)`：`W(A,C) = W`
  have hidAC : Polynomial.derivative A * C - A * Polynomial.derivative C =
      Polynomial.derivative A * B - A * Polynomial.derivative B := wronskian_eq_of_add h
  have hnegAC : Polynomial.wronskian A C = -(Polynomial.derivative A * C -
      A * Polynomial.derivative C) := by
    rw [Polynomial.wronskian]
    ring
  have hwAC : Polynomial.wronskian A C ≠ 0 := by
    rw [hnegAC, hidAC]
    exact neg_ne_zero.mpr hW
  have hdegAC := polynomial_natDegree_wronskian_lt_add hwAC
  rw [hnegAC, hidAC, Polynomial.natDegree_neg] at hdegAC
  have h2 : (Polynomial.derivative A * B - A * Polynomial.derivative B).natDegree + 1 ≤
      A.natDegree + C.natDegree := hdegAC
  -- 配对 `(B, C)`：`W(B,C) = -W`
  have hidBC : Polynomial.derivative B * C - B * Polynomial.derivative C =
      -(Polynomial.derivative A * B - A * Polynomial.derivative B) := by
    rw [← h, Polynomial.derivative_add]
    ring
  have hnegBC : Polynomial.wronskian B C = -(Polynomial.derivative B * C -
      B * Polynomial.derivative C) := by
    rw [Polynomial.wronskian]
    ring
  have hwBC : Polynomial.wronskian B C ≠ 0 := by
    rw [hnegBC, hidBC, neg_neg]
    exact hW
  have hdegBC := polynomial_natDegree_wronskian_lt_add hwBC
  rw [hnegBC, hidBC, neg_neg] at hdegBC
  have h3 : (Polynomial.derivative A * B - A * Polynomial.derivative B).natDegree + 1 ≤
      B.natDegree + C.natDegree := hdegBC
  exact ⟨h1, h2, h3⟩

/-- **多项式 Mason–Stothers 定理（经典形式）**：两两互素的 `A + B = C` 满足
`max(deg) + 1 ≤ rad(ABC)` 的次数。 -/
theorem polynomial_mason {A B C : Polynomial F}
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (h : A + B = C)
    (hAB : IsCoprime A B) (hAC : IsCoprime A C) (hBC : IsCoprime B C)
    (hW : Polynomial.derivative A * B - A * Polynomial.derivative B ≠ 0) :
    max A.natDegree (max B.natDegree C.natDegree) + 1 ≤
      (UniqueFactorizationMonoid.radical (A * B * C)).natDegree := by
  classical
  have hstep := natDegree_mul_le_radical_add_wronskian hA hB hC h hAB hAC hBC hW
  obtain ⟨hAB', hAC', hBC'⟩ := natDegree_wronskian_add_one_le_pair h hW hA hB hC
  -- `deg(ABC) = deg A + deg B + deg C`
  have hdegX : (A * B * C).natDegree = A.natDegree + B.natDegree + C.natDegree := by
    rw [Polynomial.natDegree_mul (mul_ne_zero hA hB) hC,
      Polynomial.natDegree_mul hA hB]
  -- 得到每个次数都严格小于 `r`
  have hγ : C.natDegree < (UniqueFactorizationMonoid.radical (A * B * C)).natDegree := by
    have := hstep
    rw [hdegX] at this
    omega
  have hα : A.natDegree < (UniqueFactorizationMonoid.radical (A * B * C)).natDegree := by
    have := hstep
    rw [hdegX] at this
    omega
  have hβ : B.natDegree < (UniqueFactorizationMonoid.radical (A * B * C)).natDegree := by
    have := hstep
    rw [hdegX] at this
    omega
  have hmax : max A.natDegree (max B.natDegree C.natDegree) <
      (UniqueFactorizationMonoid.radical (A * B * C)).natDegree := max_lt hα (max_lt hβ hγ)
  omega


/-- 特征零下：互素且 Wronskian 消失迫使 `A`、`B` 都是常数。 -/
theorem isConstant_of_wronskian_eq_zero [CharZero F] {A B : Polynomial F}
    (hA : A ≠ 0) (hB : B ≠ 0) (hAB : IsCoprime A B)
    (hW : Polynomial.derivative A * B - A * Polynomial.derivative B = 0) :
    A.natDegree = 0 ∧ B.natDegree = 0 := by
  have heq : Polynomial.derivative A * B = A * Polynomial.derivative B := sub_eq_zero.mp hW
  have hBdvd : B ∣ Polynomial.derivative B := by
    have h1 : B ∣ A * Polynomial.derivative B := by
      rw [← heq]
      exact dvd_mul_left B _
    exact hAB.symm.dvd_of_dvd_mul_left h1
  have hB' : Polynomial.derivative B = 0 := by
    rcases eq_or_ne (Polynomial.derivative B) 0 with h0 | hne
    · exact h0
    · exfalso
      have hdeg := Polynomial.degree_derivative_lt hB
      have hle := Polynomial.degree_le_of_dvd hBdvd hne
      exact absurd hle (not_le.mpr hdeg)
  have hAdvd : A ∣ Polynomial.derivative A := by
    have h1 : A ∣ B * Polynomial.derivative A := by
      rw [mul_comm, heq]
      exact dvd_mul_right A _
    exact hAB.dvd_of_dvd_mul_left h1
  have hA' : Polynomial.derivative A = 0 := by
    rcases eq_or_ne (Polynomial.derivative A) 0 with h0 | hne
    · exact h0
    · exfalso
      have hdeg := Polynomial.degree_derivative_lt hA
      have hle := Polynomial.degree_le_of_dvd hAdvd hne
      exact absurd hle (not_le.mpr hdeg)
  exact ⟨Polynomial.derivative_eq_zero.mp hA', Polynomial.derivative_eq_zero.mp hB'⟩

/-- **多项式 Mason–Stothers（特征零、去掉 Wronskian 假设）**：

两两互素的非零 `A + B = C`，只要 `C` 不是常数，就有
`max(deg) + 1 ≤ deg rad(A·B·C)`。 -/
theorem polynomial_mason_charZero [CharZero F] {A B C : Polynomial F}
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (h : A + B = C)
    (hAB : IsCoprime A B) (hAC : IsCoprime A C) (hBC : IsCoprime B C)
    (hCne : C.natDegree ≠ 0) :
    max A.natDegree (max B.natDegree C.natDegree) + 1 ≤
      (UniqueFactorizationMonoid.radical (A * B * C)).natDegree := by
  by_cases hW : Polynomial.derivative A * B - A * Polynomial.derivative B = 0
  · exfalso
    obtain ⟨hA0, hB0⟩ := isConstant_of_wronskian_eq_zero hA hB hAB hW
    have hle : C.natDegree ≤ max A.natDegree B.natDegree := by
      rw [← h]
      exact Polynomial.natDegree_add_le A B
    omega
  · exact polynomial_mason hA hB hC h hAB hAC hBC hW
end

end FormalDerivative
