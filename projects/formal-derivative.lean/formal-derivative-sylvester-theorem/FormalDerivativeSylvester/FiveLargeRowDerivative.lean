import FormalDerivativeSylvester.FiveMinimalLargeRow

/-!
# 大点行在 `T'` 中留下的素位幂

设 `σ(T,2e)=P^a*C`，其中 `a>0`。Canaday 的互素排斥说明 `P∤σ(T,e)`。
由 `σ(T,2e)'=T'σ(T,e-1)²`，右侧导数中的 `P` 幂只能来自 `T'`：

* `a` 为偶数时，整个 `P^a` 整除 `T'`；
* `a` 为奇数时，`P^(a-1)` 整除 `T'`。

这里不要求知道 `C` 的具体分解。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

private theorem pow_pred_dvd_derivative_pow_any (P : F2Poly) (a : ℕ) :
    P ^ (a - 1) ∣ derivative (P ^ a) := by
  by_cases ha : Even a
  · rw [derivative_pow_of_even P ha]
    exact dvd_zero _
  · have ho : Odd a := Nat.not_even_iff_odd.mp ha
    rw [derivative_pow_of_odd P ho]
    exact dvd_mul_right _ _

private theorem even_pow_dvd_derivative_mul
    (P C : F2Poly) (a : ℕ) (ha : Even a) :
    P ^ a ∣ derivative (P ^ a * C) := by
  rw [derivative_mul, derivative_pow_of_even P ha]
  simp only [zero_mul, zero_add]
  exact dvd_mul_right (P ^ a) (derivative C)

private theorem pred_pow_dvd_derivative_mul (P C : F2Poly) (a : ℕ) :
    P ^ (a - 1) ∣ derivative (P ^ a * C) := by
  rw [derivative_mul]
  apply dvd_add
  · exact dvd_mul_of_dvd_left (pow_pred_dvd_derivative_pow_any P a) C
  · have hsub : P ^ (a - 1) ∣ P ^ a := pow_dvd_pow P (Nat.sub_le a 1)
    exact dvd_mul_of_dvd_left hsub (derivative C)

/-- 从右侧乘积的导数整除传到 `T'`，消去与 `P` 互素的几何和平方。 -/
theorem large_row_pow_dvd_derivative_T_of_dvd_rhs
    {P C T : F2Poly} {e a k : ℕ}
    (hT : Irreducible T) (hTM : T.Monic)
    (hP : Irreducible P) (hPM : P.Monic) (hTP : T ≠ P)
    (he0 : 0 < e) (ha0 : 0 < a)
    (hEqT : geomSum T (2 * e) = P ^ a * C)
    (hdiv : P ^ k ∣ derivative (P ^ a * C)) :
    P ^ k ∣ derivative T := by
  have hPprime := prime_of_irreducible hP
  have hPdivS : P ∣ geomSum T (2 * e) := by
    rw [hEqT]
    exact dvd_mul_of_dvd_left (dvd_pow_self P (by omega)) C
  have hnotPG : ¬ P ∣ evenGeomSum T e := by
    intro hPG
    exact eq_self_of_dvd_geomSum_and_evenGeomSum
      hT hTM hP hPM hTP e hPdivS hPG
  have hGsq := evenGeomSum_eq_geomSum_pred_sq T e he0
  have hGdvd : ¬ P ∣ geomSum T (e - 1) := by
    intro hG
    have hG2 : P ∣ (geomSum T (e - 1)) ^ 2 := by
      rw [pow_two]
      exact dvd_mul_of_dvd_left hG _
    rw [← hGsq] at hG2
    exact hnotPG hG2
  have hPcopG : IsCoprime P (geomSum T (e - 1)) :=
    hPprime.coprime_iff_not_dvd.mpr hGdvd
  have hPkcopG2 : IsCoprime (P ^ k) ((geomSum T (e - 1)) ^ 2) :=
    hPcopG.pow_left.pow_right
  have hderEq : derivative T * (geomSum T (e - 1)) ^ 2 =
      derivative (geomSum T (2 * e)) := by
    rw [derivative_geomSum_two_mul_eq_geomSum_pred_sq_mul_derivative T e he0]
    exact mul_comm _ _
  have hdiv' : P ^ k ∣ derivative T * (geomSum T (e - 1)) ^ 2 := by
    rw [hderEq, hEqT]
    exact hdiv
  exact hPkcopG2.dvd_of_dvd_mul_right hdiv'

/-- 偶数指数时，完整的 `P^a` 留在 `T'` 中。 -/
theorem large_row_even_exponent_pow_dvd_derivative_T
    {P C T : F2Poly} {e a : ℕ}
    (hT : Irreducible T) (hTM : T.Monic)
    (hP : Irreducible P) (hPM : P.Monic) (hTP : T ≠ P)
    (he0 : 0 < e) (ha0 : 0 < a) (ha : Even a)
    (hEqT : geomSum T (2 * e) = P ^ a * C) :
    P ^ a ∣ derivative T :=
  large_row_pow_dvd_derivative_T_of_dvd_rhs
    hT hTM hP hPM hTP he0 ha0 hEqT (even_pow_dvd_derivative_mul P C a ha)

/-- 奇数指数时，`P^(a-1)` 留在 `T'` 中。 -/
theorem large_row_odd_exponent_pred_pow_dvd_derivative_T
    {P C T : F2Poly} {e a : ℕ}
    (hT : Irreducible T) (hTM : T.Monic)
    (hP : Irreducible P) (hPM : P.Monic) (hTP : T ≠ P)
    (he0 : 0 < e) (ha0 : 0 < a)
    (hEqT : geomSum T (2 * e) = P ^ a * C) :
    P ^ (a - 1) ∣ derivative T :=
  large_row_pow_dvd_derivative_T_of_dvd_rhs
    hT hTM hP hPM hTP he0 ha0 hEqT (pred_pow_dvd_derivative_mul P C a)

end

end FormalDerivativeSylvester
