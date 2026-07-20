import FormalDerivativeSylvester.FiveMinimalLargeRow

/-!
# 大点行在 `T'` 中留下的素位幂

设 `σ(T,2e)=P^a C`，其中 `a>0`。Canaday 的互素排斥说明 `P∤σ(T,e)`。
由 `σ(T,2e)'=T'σ(T,e-1)²`，右侧导数中的 `P` 幂只能来自 `T'`：

* `a` 为偶数时，整个 `P^a` 整除 `T'`；
* `a` 为奇数时，`P^(a-1)` 整除 `T'`。

这里不要求知道 `C` 的具体分解，只使用原局部方程。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

private theorem first_pow_dvd_derivative_four_pow_of_even
    (P Q R S : F2Poly) (a b c d : ℕ) (ha : Even a) :
    P ^ a ∣ derivative (P ^ a * Q ^ b * R ^ c * S ^ d) := by
  have hda : derivative (P ^ a) = 0 := derivative_pow_of_even P ha
  rw [derivative_four_pow_expand, hda]
  simp only [zero_mul, zero_add]
  apply dvd_add
  · apply dvd_add
    · exact ⟨derivative (Q ^ b) * R ^ c * S ^ d, by ring⟩
    · exact ⟨Q ^ b * derivative (R ^ c) * S ^ d, by ring⟩
  · exact ⟨Q ^ b * R ^ c * derivative (S ^ d), by ring⟩

private theorem first_pred_pow_dvd_derivative_four_pow
    (P Q R S : F2Poly) (a b c d : ℕ) :
    P ^ (a - 1) ∣ derivative (P ^ a * Q ^ b * R ^ c * S ^ d) := by
  have hprod := pred_four_pow_dvd_derivative_four_pow P Q R S a b c d
  have hmove : P ^ (a - 1) ∣
      P ^ (a - 1) * Q ^ (b - 1) * R ^ (c - 1) * S ^ (d - 1) := by
    refine ⟨Q ^ (b - 1) * R ^ (c - 1) * S ^ (d - 1), ?_⟩
    ring
  exact dvd_trans hmove hprod

theorem pow_dvd_derivative_T_of_dvd_derivative_rhs
    {P Q R S T : F2Poly} {e a b c d k : ℕ}
    (hT : Irreducible T) (hTM : T.Monic)
    (hP : Irreducible P) (hPM : P.Monic) (hTP : T ≠ P)
    (he0 : 0 < e) (ha0 : 0 < a)
    (hEqT : geomSum T (2 * e) = P ^ a * Q ^ b * R ^ c * S ^ d)
    (hdiv : P ^ k ∣ derivative (P ^ a * Q ^ b * R ^ c * S ^ d)) :
    P ^ k ∣ derivative T := by
  have hPprime := prime_of_irreducible hP
  have hPdivS : P ∣ geomSum T (2 * e) := by
    rw [hEqT]
    have hPa : P ∣ P ^ a := dvd_pow_self P (by omega)
    exact ((hPa.mul_right _).mul_right _).mul_right _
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
    {P Q R S T : F2Poly} {e a b c d : ℕ}
    (hT : Irreducible T) (hTM : T.Monic)
    (hP : Irreducible P) (hPM : P.Monic) (hTP : T ≠ P)
    (he0 : 0 < e) (ha0 : 0 < a) (ha : Even a)
    (hEqT : geomSum T (2 * e) = P ^ a * Q ^ b * R ^ c * S ^ d) :
    P ^ a ∣ derivative T :=
  pow_dvd_derivative_T_of_dvd_derivative_rhs hT hTM hP hPM hTP he0 ha0 hEqT
    (first_pow_dvd_derivative_four_pow_of_even P Q R S a b c d ha)

/-- 奇数指数时，`P^(a-1)` 留在 `T'` 中。 -/
theorem large_row_odd_exponent_pred_pow_dvd_derivative_T
    {P Q R S T : F2Poly} {e a b c d : ℕ}
    (hT : Irreducible T) (hTM : T.Monic)
    (hP : Irreducible P) (hPM : P.Monic) (hTP : T ≠ P)
    (he0 : 0 < e) (ha0 : 0 < a)
    (hEqT : geomSum T (2 * e) = P ^ a * Q ^ b * R ^ c * S ^ d) :
    P ^ (a - 1) ∣ derivative T :=
  pow_dvd_derivative_T_of_dvd_derivative_rhs hT hTM hP hPM hTP he0 ha0 hEqT
    (first_pred_pow_dvd_derivative_four_pow P Q R S a b c d)

end

end FormalDerivativeSylvester
