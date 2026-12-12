import FormalDerivativeSzpiro.Bootstrap
import FormalDerivative.Algebra.FunctionFieldPolynomialMason
import FormalDerivative.Algebra.FunctionFieldWronskianDegree

/-!
# Mordell 方程六倍界（多项式模型，特征零）

对互素的 `A, B ∈ F[X]`，`D = A³ − B² ≠ 0` 且 `A, B` 不全为常数：

`deg D + 7 ≤ 6 · deg rad(D)`。

证明链：Mason 主定理 `polynomial_mason_charZero` 作用于三元组 `(A³, −B², D)`；
两两互素把乘积根基拆成三个根基之和，`rad(Aⁿ) = rad(A)` 把幂的根基压回底；
若原六倍界取等，则立方项和平方项同次，Wronskian 首项相消再省一次。

这是 Szpiro 主线的首个里程碑——六倍界接到 Mason。
一般函数域（任意亏格）的实例化在 `GeneralField.lean` 继续。
-/

namespace FormalDerivative.Szpiro

open Polynomial UniqueFactorizationMonoid

noncomputable section

variable {F : Type*} [Field F] [DecidableEq F] [CharZero F]

/-- Mordell 三元组互素性：`A³` 与 `D = A³ − B²` 互素。 -/
theorem isCoprime_mordell_left {A B : Polynomial F} (hA : A ≠ 0)
    (hAB : IsCoprime A B) : IsCoprime (A ^ 3) (A ^ 3 - B ^ 2) :=
  EuclideanDomain.isCoprime_of_dvd
    (fun ⟨h0, _h1⟩ => pow_ne_zero 3 hA h0)
    (fun p hp _ hpa hpd => hp <|
      ((hAB.pow_left (m := 3)).pow_right (n := 2)).isUnit_of_dvd'
        hpa
        (by
          have : B ^ 2 = A ^ 3 - (A ^ 3 - B ^ 2) := by ring
          rw [this]
          exact dvd_sub hpa hpd))

/-- Mordell 三元组互素性：`−B²` 与 `D = A³ − B²` 互素。 -/
theorem isCoprime_mordell_right {A B : Polynomial F} (hB : B ≠ 0)
    (hAB : IsCoprime A B) : IsCoprime (-B ^ 2) (A ^ 3 - B ^ 2) :=
  EuclideanDomain.isCoprime_of_dvd
    (fun ⟨h0, _h1⟩ => neg_ne_zero.mpr (pow_ne_zero 2 hB) h0)
    (fun p hp _ hpb hpd => hp <|
      ((hAB.pow_left (m := 3)).pow_right (n := 2)).isUnit_of_dvd'
        (by
          have : A ^ 3 = (A ^ 3 - B ^ 2) + B ^ 2 := by ring
          rw [this]
          exact dvd_add hpd (dvd_neg.mp hpb))
        (dvd_neg.mp hpb))

/-- The affine bound is strict: equality in the first degree estimate
would force equal degrees, so the Wronskian loses another degree. -/
theorem mordell_sixfold_strict {A B : Polynomial F} (hA : A ≠ 0) (hB : B ≠ 0)
    (hAB : IsCoprime A B) (hD : A ^ 3 - B ^ 2 ≠ 0)
    (hne : A.natDegree ≠ 0 ∨ B.natDegree ≠ 0) :
    (A ^ 3 - B ^ 2).natDegree + 7 ≤
      6 * (radical (A ^ 3 - B ^ 2)).natDegree := by
  set D := A ^ 3 - B ^ 2 with hDdef
  have hX : A ^ 3 ≠ 0 := pow_ne_zero 3 hA
  have hY : -B ^ 2 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hB)
  have hXY : IsCoprime (A ^ 3) (-B ^ 2) := ((hAB.pow_left (m := 3)).pow_right (n := 2)).neg_right
  have hXD : IsCoprime (A ^ 3) D := by
    rw [hDdef]
    exact isCoprime_mordell_left hA hAB
  have hYD : IsCoprime (-B ^ 2) D := by
    rw [hDdef]
    exact isCoprime_mordell_right hB hAB
  have hne' : (A ^ 3).natDegree ≠ 0 ∨ (-B ^ 2).natDegree ≠ 0 := by
    rcases hne with h | h
    · exact .inl (by rw [natDegree_pow A 3]; omega)
    · exact .inr (by
        rw [show (-B ^ 2) = (-1 : Polynomial F) * B ^ 2 by ring,
          natDegree_mul isUnit_neg_one.ne_zero (pow_ne_zero 2 hB), natDegree_pow B 2]
        omega)
  have hm := polynomial_mason_charZero hX hY hD
    (by rw [hDdef, sub_eq_add_neg] : A ^ 3 + -B ^ 2 = D) hXY hXD hYD hne'
  have hd : D.natDegree + 1 ≤ (radical (A ^ 3 * -B ^ 2 * D)).natDegree :=
    Nat.add_le_add_right (le_max_right _ _ |>.trans (le_max_right _ _)) 1 |>.trans hm
  have ha : (A ^ 3).natDegree + 1 ≤ (radical (A ^ 3 * -B ^ 2 * D)).natDegree :=
    Nat.add_le_add_right (le_max_left _ _) 1 |>.trans hm
  have hb : ((-B ^ 2)).natDegree + 1 ≤ (radical (A ^ 3 * -B ^ 2 * D)).natDegree :=
    Nat.add_le_add_right (le_max_left _ _ |>.trans (le_max_right _ _)) 1 |>.trans hm
  have hrelXY : IsRelPrime (A ^ 3) (-B ^ 2) := hXY.isRelPrime
  have hrelZ : IsRelPrime (A ^ 3 * -B ^ 2) D := (IsCoprime.mul_left hXD hYD).isRelPrime
  have hrprod : radical (A ^ 3 * -B ^ 2 * D) =
      radical (A ^ 3) * radical (-B ^ 2) * radical D := by
    rw [radical_mul hrelZ, radical_mul hrelXY]
  have hrX : radical (A ^ 3) = radical A := radical_pow A (by decide)
  have hrY : radical (-B ^ 2) = radical B := by
    rw [show (-B ^ 2) = (-1 : Polynomial F) * B ^ 2 by ring,
      radical_mul_of_isUnit_left (isUnit_one.neg), radical_pow B (by decide)]
  have hdeg : (radical (A ^ 3 * -B ^ 2 * D)).natDegree =
      (radical A).natDegree + (radical B).natDegree + (radical D).natDegree := by
    rw [hrprod, hrX, hrY,
      natDegree_mul (mul_ne_zero radical_ne_zero radical_ne_zero) radical_ne_zero,
      natDegree_mul radical_ne_zero radical_ne_zero]
  have hra : (radical A).natDegree ≤ A.natDegree := by
    have hne : EuclideanDomain.divRadical A ≠ 0 := EuclideanDomain.divRadical_ne_zero hA
    nth_rw 2 [← EuclideanDomain.radical_mul_divRadical (a := A)]
    rw [natDegree_mul radical_ne_zero hne]
    exact Nat.le_add_right _ _
  have hrb : (radical B).natDegree ≤ B.natDegree := by
    have hne : EuclideanDomain.divRadical B ≠ 0 := EuclideanDomain.divRadical_ne_zero hB
    nth_rw 2 [← EuclideanDomain.radical_mul_divRadical (a := B)]
    rw [natDegree_mul radical_ne_zero hne]
    exact Nat.le_add_right _ _
  have h3a : 3 * (radical A).natDegree + 1 ≤
      (radical (A ^ 3 * -B ^ 2 * D)).natDegree := by
    have hnp : (A ^ 3).natDegree = 3 * A.natDegree := natDegree_pow A 3
    omega
  have h2b : 2 * (radical B).natDegree + 1 ≤
      (radical (A ^ 3 * -B ^ 2 * D)).natDegree := by
    have hn : ((-B ^ 2)).natDegree = 2 * B.natDegree := by
      simp [natDegree_pow B 2]
    omega
  by_contra hfail
  have heq : (A ^ 3).natDegree = (-B ^ 2).natDegree := by
    have hx := natDegree_pow A 3
    have hy : (-B ^ 2).natDegree = 2 * B.natDegree := by simp [natDegree_pow]
    omega
  have hw : derivative (A ^ 3) * (-B ^ 2) - A ^ 3 * derivative (-B ^ 2) ≠ 0 := by
    intro h
    obtain ⟨hx,hy⟩ := isConstant_of_wronskian_eq_zero hX hY hXY h
    exact hne'.elim (fun h => h hx) (fun h => h hy)
  have hwdeg := natDegree_wronskian_add_two_le hX heq hw
  have hmul := natDegree_mul_le_radical_add_wronskian hX hY hD
    (by rw [hDdef, sub_eq_add_neg] : A ^ 3 + -B ^ 2 = D) hXY hXD hYD hw
  rw [natDegree_mul (mul_ne_zero hX hY) hD, natDegree_mul hX hY] at hmul
  omega

/-- Original sixfold statement, retained for callers. -/
theorem mordell_sixfold {A B : Polynomial F} (hA : A ≠ 0) (hB : B ≠ 0)
    (hAB : IsCoprime A B) (hD : A ^ 3 - B ^ 2 ≠ 0)
    (hne : A.natDegree ≠ 0 ∨ B.natDegree ≠ 0) :
    (A ^ 3 - B ^ 2).natDegree ≤
      6 * (radical (A ^ 3 - B ^ 2)).natDegree - 6 := by
  have := mordell_sixfold_strict hA hB hAB hD hne
  omega

end

end FormalDerivative.Szpiro
