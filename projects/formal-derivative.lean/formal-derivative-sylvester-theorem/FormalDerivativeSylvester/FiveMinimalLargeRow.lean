import FormalDerivativeSylvester.FiveMinimalLargeHits
import FormalDerivativeSylvester.CaseThreeA13aFinal

set_option maxHeartbeats 12800000

/-!
# 四最小点配置的大次数位行

大次数位 `T` 的局部方程右侧只有四个最小素位。其导数含有
`P^(a5-1) Q^(b5-1) R^(c5-1) S^(d5-1)`。另一方面，
`σ(T,2e)' = T' * σ(T,e-1)^2` 的次数小于 `(2e-1)deg T`。
结合次数守恒与 `deg T=mδ`，得到 `2≤m≤3`。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

private theorem pred_pow_dvd_derivative_pow_four (P : F2Poly) (n : ℕ) :
    P ^ (n - 1) ∣ derivative (P ^ n) := by
  by_cases hn : Even n
  · rw [derivative_pow_of_even P hn]
    exact dvd_zero _
  · have ho : Odd n := Nat.not_even_iff_odd.mp hn
    rw [derivative_pow_of_odd P ho]
    exact dvd_mul_right _ _

private theorem derivative_four_pow_expand (P Q R S : F2Poly) (a b c d : ℕ) :
    derivative (P ^ a * Q ^ b * R ^ c * S ^ d) =
      derivative (P ^ a) * Q ^ b * R ^ c * S ^ d +
        P ^ a * derivative (Q ^ b) * R ^ c * S ^ d +
          P ^ a * Q ^ b * derivative (R ^ c) * S ^ d +
            P ^ a * Q ^ b * R ^ c * derivative (S ^ d) := by
  rw [show P ^ a * Q ^ b * R ^ c * S ^ d =
    (P ^ a * Q ^ b * R ^ c) * S ^ d by ring,
    derivative_mul, show P ^ a * Q ^ b * R ^ c = (P ^ a * Q ^ b) * R ^ c by ring,
    derivative_mul, derivative_mul]
  ring

/-- 四素幂乘积导数的公共幂因子。 -/
theorem pred_four_pow_dvd_derivative_four_pow
    (P Q R S : F2Poly) (a b c d : ℕ) :
    P ^ (a - 1) * Q ^ (b - 1) * R ^ (c - 1) * S ^ (d - 1) ∣
      derivative (P ^ a * Q ^ b * R ^ c * S ^ d) := by
  have hpa := pred_pow_dvd_derivative_pow_four P a
  have hqb := pred_pow_dvd_derivative_pow_four Q b
  have hrc := pred_pow_dvd_derivative_pow_four R c
  have hsd := pred_pow_dvd_derivative_pow_four S d
  have hPb : P ^ (a - 1) ∣ P ^ a := pow_dvd_pow P (Nat.sub_le a 1)
  have hQb : Q ^ (b - 1) ∣ Q ^ b := pow_dvd_pow Q (Nat.sub_le b 1)
  have hRc : R ^ (c - 1) ∣ R ^ c := pow_dvd_pow R (Nat.sub_le c 1)
  have hSd : S ^ (d - 1) ∣ S ^ d := pow_dvd_pow S (Nat.sub_le d 1)
  rw [derivative_four_pow_expand]
  exact dvd_add
    (dvd_add
      (dvd_add
        (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul hpa hQb) hRc) hSd)
        (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul hPb hqb) hRc) hSd))
      (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul hPb hQb) hrc) hSd))
    (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul hPb hQb) hRc) hsd)

/-- 大次数位行的导数次数不等式。 -/
theorem large_row_derivative_sum_lt
    {P Q R S T : F2Poly} {e a5 b5 c5 d5 : ℕ}
    (hT : Irreducible T) (hTM : T.Monic) (he0 : 0 < e)
    (hP0 : P ≠ 0) (hQ0 : Q ≠ 0) (hR0 : R ≠ 0) (hS0 : S ≠ 0)
    (hQdeg : Q.natDegree = P.natDegree)
    (hRdeg : R.natDegree = P.natDegree)
    (hSdeg : S.natDegree = P.natDegree)
    (hEqT : geomSum T (2 * e) = P ^ a5 * Q ^ b5 * R ^ c5 * S ^ d5) :
    ((a5 - 1) + (b5 - 1) + (c5 - 1) + (d5 - 1)) * P.natDegree <
      (2 * e - 1) * T.natDegree := by
  have hPa0 : P ^ (a5 - 1) ≠ 0 := pow_ne_zero _ hP0
  have hQa0 : Q ^ (b5 - 1) ≠ 0 := pow_ne_zero _ hQ0
  have hRa0 : R ^ (c5 - 1) ≠ 0 := pow_ne_zero _ hR0
  have hSa0 : S ^ (d5 - 1) ≠ 0 := pow_ne_zero _ hS0
  have hdiv := pred_four_pow_dvd_derivative_four_pow P Q R S a5 b5 c5 d5
  have hderEq : derivative T * (geomSum T (e - 1)) ^ 2 =
      derivative (P ^ a5 * Q ^ b5 * R ^ c5 * S ^ d5) := by
    calc
      derivative T * (geomSum T (e - 1)) ^ 2 =
          derivative (geomSum T (2 * e)) := by
        rw [derivative_geomSum_two_mul_eq_geomSum_pred_sq_mul_derivative T e he0]
        exact mul_comm _ _
      _ = derivative (P ^ a5 * Q ^ b5 * R ^ c5 * S ^ d5) := by rw [hEqT]
  have hTder0 : derivative T ≠ 0 := derivative_ne_zero_of_irreducible hT
  have hG0 : geomSum T (e - 1) ≠ 0 := geomSum_ne_zero hT (e - 1)
  have hleft0 : derivative T * (geomSum T (e - 1)) ^ 2 ≠ 0 :=
    mul_ne_zero hTder0 (pow_ne_zero 2 hG0)
  have hdiv' : P ^ (a5 - 1) * Q ^ (b5 - 1) * R ^ (c5 - 1) * S ^ (d5 - 1) ∣
      derivative T * (geomSum T (e - 1)) ^ 2 := by
    rw [hderEq]
    exact hdiv
  have hdegLe := natDegree_le_of_dvd hdiv' hleft0
  have hdegLeft : natDegree
      (P ^ (a5 - 1) * Q ^ (b5 - 1) * R ^ (c5 - 1) * S ^ (d5 - 1)) =
      ((a5 - 1) + (b5 - 1) + (c5 - 1) + (d5 - 1)) * P.natDegree := by
    rw [show P ^ (a5 - 1) * Q ^ (b5 - 1) * R ^ (c5 - 1) * S ^ (d5 - 1) =
      P ^ (a5 - 1) * (Q ^ (b5 - 1) * (R ^ (c5 - 1) * S ^ (d5 - 1))) by ring,
      natDegree_mul hPa0 (mul_ne_zero hQa0 (mul_ne_zero hRa0 hSa0)),
      natDegree_mul hQa0 (mul_ne_zero hRa0 hSa0),
      natDegree_mul hRa0 hSa0,
      natDegree_pow, natDegree_pow, natDegree_pow, natDegree_pow,
      hQdeg, hRdeg, hSdeg]
    ring
  have hTpos := natDegree_pos_of_monic_irreducible hT hTM
  have hTderLt : (derivative T).natDegree < T.natDegree :=
    natDegree_derivative_lt (Nat.ne_of_gt hTpos)
  have hGmonic := geomSum_monic hT hTM (e - 1)
  have hGdeg : (geomSum T (e - 1)).natDegree = (e - 1) * T.natDegree :=
    natDegree_geomSum hT hTM (e - 1)
  have hdegRight : (derivative T * (geomSum T (e - 1)) ^ 2).natDegree <
      (2 * e - 1) * T.natDegree := by
    calc
      (derivative T * (geomSum T (e - 1)) ^ 2).natDegree =
          (derivative T).natDegree + 2 * ((e - 1) * T.natDegree) := by
        rw [natDegree_mul hTder0 (pow_ne_zero 2 hG0), natDegree_pow, hGdeg]
      _ < T.natDegree + 2 * ((e - 1) * T.natDegree) := by
        exact Nat.add_lt_add_right hTderLt _
      _ = (2 * e - 1) * T.natDegree := by
        cases e with
        | zero => omega
        | succ n =>
          have he : n + 1 - 1 = n := by omega
          have hk : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
          rw [he, hk]
          ring
  rw [hdegLeft] at hdegLe
  exact lt_of_le_of_lt hdegLe hdegRight

/-- 次数方程与导数间隙把大次数商限制为 `m=2` 或 `m=3`。 -/
theorem large_row_m_eq_two_or_three
    {P Q R S T : F2Poly} {e m a5 b5 c5 d5 : ℕ}
    (hP : Irreducible P) (hPM : P.Monic)
    (he0 : 0 < e) (hm2 : 2 ≤ m)
    (hmD : T.natDegree = m * P.natDegree)
    (hdegT : 2 * e * T.natDegree =
      a5 * P.natDegree + b5 * Q.natDegree + c5 * R.natDegree + d5 * S.natDegree)
    (hQdeg : Q.natDegree = P.natDegree)
    (hRdeg : R.natDegree = P.natDegree)
    (hSdeg : S.natDegree = P.natDegree)
    (hder : ((a5 - 1) + (b5 - 1) + (c5 - 1) + (d5 - 1)) * P.natDegree <
      (2 * e - 1) * T.natDegree) :
    m = 2 ∨ m = 3 := by
  have hδ : 0 < P.natDegree := natDegree_pos_of_monic_irreducible hP hPM
  rw [hQdeg, hRdeg, hSdeg] at hdegT
  rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul] at hdegT
  have hsumEq : 2 * e * m = a5 + b5 + c5 + d5 := by
    rw [hmD, show 2 * e * (m * P.natDegree) = (2 * e * m) * P.natDegree by ring] at hdegT
    exact Nat.mul_right_cancel hδ hdegT
  rw [hmD, show (2 * e - 1) * (m * P.natDegree) =
    ((2 * e - 1) * m) * P.natDegree by ring] at hder
  have hLt : (a5 - 1) + (b5 - 1) + (c5 - 1) + (d5 - 1) <
      (2 * e - 1) * m := (Nat.mul_lt_mul_right hδ).mp hder
  have hK : (2 * e - 1) * m = 2 * e * m - m := by
    rw [Nat.sub_mul, Nat.one_mul]
  rw [hK] at hLt
  have hcover : a5 + b5 + c5 + d5 ≤
      (a5 - 1) + (b5 - 1) + (c5 - 1) + (d5 - 1) + 4 := by
    omega
  have hsumEq' : a5 + b5 + c5 + d5 = 2 * e * m := hsumEq.symm
  rw [hsumEq'] at hcover
  have hmain : m < 4 := by omega
  omega

end

end FormalDerivativeSylvester
