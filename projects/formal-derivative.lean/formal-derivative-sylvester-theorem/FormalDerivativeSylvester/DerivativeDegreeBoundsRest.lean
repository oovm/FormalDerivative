import FormalDerivativeSylvester.DerivativeDegreeBounds

set_option maxHeartbeats 6400000

/-!
# Lemma 2.3 剩余的导数次数下界

对任意 `n`，`P^(n-1)` 都整除 `derivative (P^n)`：`n` 为偶数时导数为零，
`n` 为奇数时导数恰为 `P^(n-1) * P'`。因此三素幂乘积的导数总含有
`P^(a-1) Q^(b-1) R^(c-1)` 因子。

若知道更多奇偶信息，还可以把偶数指数对应的因子从 `n-1` 加强为 `n`：
偶数项自身的导数虽为零，但另外两项仍带有完整的 `P^n`（或 `Q^n`、`R^n`）。
以下结论均不需要对 `P,Q,R` 加首一条件，也不对 `b=0` 作特殊处理。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

/-- 单个素幂的导数总被 `P^(n-1)` 整除。 -/
private theorem pred_pow_dvd_derivative_pow (P : F2Poly) (n : ℕ) :
    P ^ (n - 1) ∣ derivative (P ^ n) := by
  by_cases hn : Even n
  · rw [derivative_pow_of_even P hn]
    exact dvd_zero _
  · have ho : Odd n := Nat.not_even_iff_odd.mp hn
    rw [derivative_pow_of_odd P ho]
    exact dvd_mul_right _ _

/-- 三乘积导数的 Leibniz 展开，统一写成三项。 -/
private theorem derivative_three_pow_expand (P Q R : F2Poly) (a b c : ℕ) :
    derivative (P ^ a * Q ^ b * R ^ c) =
      derivative (P ^ a) * Q ^ b * R ^ c +
        P ^ a * derivative (Q ^ b) * R ^ c +
          P ^ a * Q ^ b * derivative (R ^ c) := by
  rw [show P ^ a * Q ^ b * R ^ c = (P ^ a * Q ^ b) * R ^ c by ring,
    derivative_mul, derivative_mul]
  ring

/--
**统一整除因子。** 不需要任何奇偶前提，
`P^(a-1) Q^(b-1) R^(c-1)` 整除 `derivative (P^a Q^b R^c)`。
特别地，指数为 `0` 时自然数减法给出 `0`，结论仍成立。
-/
theorem pred_pow_mul_pred_pow_mul_pred_pow_dvd_derivative_three_pow
    (P Q R : F2Poly) (a b c : ℕ) :
    P ^ (a - 1) * Q ^ (b - 1) * R ^ (c - 1) ∣
      derivative (P ^ a * Q ^ b * R ^ c) := by
  have hpa : P ^ (a - 1) ∣ derivative (P ^ a) :=
    pred_pow_dvd_derivative_pow P a
  have hqb : Q ^ (b - 1) ∣ derivative (Q ^ b) :=
    pred_pow_dvd_derivative_pow Q b
  have hrc : R ^ (c - 1) ∣ derivative (R ^ c) :=
    pred_pow_dvd_derivative_pow R c
  have hPb : P ^ (a - 1) ∣ P ^ a :=
    pow_dvd_pow P (Nat.sub_le a 1)
  have hQb : Q ^ (b - 1) ∣ Q ^ b :=
    pow_dvd_pow Q (Nat.sub_le b 1)
  have hRc : R ^ (c - 1) ∣ R ^ c :=
    pow_dvd_pow R (Nat.sub_le c 1)
  rw [derivative_three_pow_expand]
  · exact dvd_add
      (dvd_add
        (mul_dvd_mul (mul_dvd_mul hpa hQb) hRc)
        (mul_dvd_mul (mul_dvd_mul hPb hqb) hRc))
      (mul_dvd_mul (mul_dvd_mul hPb hQb) hrc)

/-- 导数公共因子中按奇偶加强后的指数：偶数取 `n`，奇数取 `n-1`。 -/
def parityFactorExp (n : ℕ) : ℕ :=
  if Even n then n else n - 1

private theorem parityFactorExp_le (n : ℕ) : parityFactorExp n ≤ n := by
  unfold parityFactorExp
  split_ifs <;> omega

/-- 偶数指数时因子可提升为完整的 `P^n`；奇数时仍为 `P^(n-1)`。 -/
private theorem parityFactorExp_pow_dvd_derivative_pow (P : F2Poly) (n : ℕ) :
    P ^ parityFactorExp n ∣ derivative (P ^ n) := by
  by_cases hn : Even n
  · rw [show parityFactorExp n = n by simp [parityFactorExp, hn],
      derivative_pow_of_even P hn]
    exact dvd_zero _
  · rw [show parityFactorExp n = n - 1 by simp [parityFactorExp, hn]]
    exact pred_pow_dvd_derivative_pow P n

/-- 奇偶加强版的三素幂导数整除因子。 -/
private theorem parity_factor_dvd_derivative_three_pow
    (P Q R : F2Poly) (a b c : ℕ) :
    P ^ parityFactorExp a * Q ^ parityFactorExp b * R ^ parityFactorExp c ∣
      derivative (P ^ a * Q ^ b * R ^ c) := by
  have hpa := parityFactorExp_pow_dvd_derivative_pow P a
  have hqb := parityFactorExp_pow_dvd_derivative_pow Q b
  have hrc := parityFactorExp_pow_dvd_derivative_pow R c
  have hPb : P ^ parityFactorExp a ∣ P ^ a :=
    pow_dvd_pow P (parityFactorExp_le a)
  have hQb : Q ^ parityFactorExp b ∣ Q ^ b :=
    pow_dvd_pow Q (parityFactorExp_le b)
  have hRc : R ^ parityFactorExp c ∣ R ^ c :=
    pow_dvd_pow R (parityFactorExp_le c)
  rw [derivative_three_pow_expand]
  exact dvd_add
    (dvd_add
      (mul_dvd_mul (mul_dvd_mul hpa hQb) hRc)
      (mul_dvd_mul (mul_dvd_mul hPb hqb) hRc))
    (mul_dvd_mul (mul_dvd_mul hPb hQb) hrc)

/-- 由导数的非零性、整除关系和 `natDegree S' < natDegree S` 得次数下界。 -/
private theorem natDegree_lt_of_pow_factor_dvd
    {P Q R S : F2Poly} {a b c u v w : ℕ}
    (hS : Irreducible S) (hSM : S.Monic)
    (hP : Irreducible P) (hQ : Irreducible Q) (hR : Irreducible R)
    (hEq : geomSum S 2 = P ^ a * Q ^ b * R ^ c)
    (hdiv : P ^ u * Q ^ v * R ^ w ∣
      derivative (P ^ a * Q ^ b * R ^ c)) :
    u * P.natDegree + v * Q.natDegree + w * R.natDegree < S.natDegree := by
  have hSder0 : derivative S ≠ 0 := derivative_ne_zero_of_irreducible hS
  have hderEq : derivative S = derivative (P ^ a * Q ^ b * R ^ c) := by
    rw [← derivative_geomSum_two S, hEq]
  have hdivS : P ^ u * Q ^ v * R ^ w ∣ derivative S := by
    rw [hderEq]
    exact hdiv
  have hdegLe := natDegree_le_of_dvd hdivS hSder0
  rw [natDegree_three_pow hP.ne_zero hQ.ne_zero hR.ne_zero u v w] at hdegLe
  have hSpos := natDegree_pos_of_monic_irreducible hS hSM
  have hSderLt : (derivative S).natDegree < S.natDegree :=
    natDegree_derivative_lt (Nat.ne_of_gt hSpos)
  omega

/--
**无奇偶前提的公共因子次数下界。** 对任意 `a,b,c`（包括 `0`）都有
`(a-1)degP+(b-1)degQ+(c-1)degR < degS`。
特别地，`a,b,c` 均为奇数时，这就是
`(a-1)degP+(b-1)degQ+(c-1)degR < degS`。
-/
theorem natDegree_lt_of_geomSum_two_eq_three_pow_general
    {P Q R S : F2Poly} {a b c : ℕ}
    (hS : Irreducible S) (hSM : S.Monic)
    (hP : Irreducible P) (hQ : Irreducible Q) (hR : Irreducible R)
    (hEq : geomSum S 2 = P ^ a * Q ^ b * R ^ c) :
    (a - 1) * P.natDegree + (b - 1) * Q.natDegree +
      (c - 1) * R.natDegree < S.natDegree := by
  exact natDegree_lt_of_pow_factor_dvd hS hSM hP hQ hR hEq
    (pred_pow_mul_pred_pow_mul_pred_pow_dvd_derivative_three_pow P Q R a b c)

/--
**按奇偶加强的统一次数下界。** `parityFactorExp n` 在 `n` 为偶数时等于
`n`，在 `n` 为奇数时等于 `n-1`。因此：

* `a` 偶、`c` 奇时得到
  `a degP+parityFactorExp b degQ+(c-1)degR < degS`；
  当 `b=0` 时 `parityFactorExp b=0`，当 `b` 奇时中间项为 `(b-1)degQ`。
* `c` 偶时得到
  `parityFactorExp a degP+parityFactorExp b degQ+c degR < degS`；
  若只需要公共因子形式，可把前两项都弱化为 `(a-1)degP`、`(b-1)degQ`。
* `a,b,c` 均奇时就是所需的
  `(a-1)degP+(b-1)degQ+(c-1)degR < degS`。

若没有 `degP=degQ` 等次数关系，不能把不同素多项式的次数随意合并。
-/
theorem natDegree_lt_of_geomSum_two_eq_three_pow_parity
    {P Q R S : F2Poly} {a b c : ℕ}
    (hS : Irreducible S) (hSM : S.Monic)
    (hP : Irreducible P) (hQ : Irreducible Q) (hR : Irreducible R)
    (hEq : geomSum S 2 = P ^ a * Q ^ b * R ^ c) :
    parityFactorExp a * P.natDegree + parityFactorExp b * Q.natDegree +
      parityFactorExp c * R.natDegree < S.natDegree := by
  exact natDegree_lt_of_pow_factor_dvd hS hSM hP hQ hR hEq
    (parity_factor_dvd_derivative_three_pow P Q R a b c)

/-- **三个指数均为偶数时局部等式不可能成立**：右端导数为零，与 `S'≠0` 矛盾。 -/
theorem false_of_geomSum_two_eq_three_pow_all_even
    {P Q R S : F2Poly} {a b c : ℕ}
    (hS : Irreducible S)
    (ha : Even a) (hb : Even b) (hc : Even c)
    (hEq : geomSum S 2 = P ^ a * Q ^ b * R ^ c) : False := by
  have hderEq : derivative S = derivative (P ^ a * Q ^ b * R ^ c) := by
    rw [← derivative_geomSum_two S, hEq]
  have hder0 : derivative (P ^ a * Q ^ b * R ^ c) = 0 := by
    rw [derivative_three_pow_expand,
      derivative_pow_of_even P ha, derivative_pow_of_even Q hb,
      derivative_pow_of_even R hc]
    ring
  have hSder0 : derivative S = 0 := by
    rw [hderEq, hder0]
  exact derivative_ne_zero_of_irreducible hS hSder0

end

end FormalDerivativeSylvester
