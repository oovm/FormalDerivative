import FormalDerivativeSylvester.FiveMinimalLargeRow

/-!
# 任意次数排列的大点行导数估计

`σ(T,2e)=P^aQ^bR^cS^d` 时，右侧导数含公共因子
`P^(a-1)Q^(b-1)R^(c-1)S^(d-1)`。消去与这些素位关系尚未使用的几何和因子后，
仍可直接比较该乘积与 `T'σ(T,e-1)²` 的次数，得到加权不等式
`(a-1)δP+(b-1)δQ+(c-1)δR+(d-1)δS < (2e-1)deg T`。
本文件不要求 `P,Q,R,S` 同度，也不要求它们小于 `T`。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

/-- 四素幂乘积的预测导子因子次数严格小于 `(2e-1)deg T`。 -/
theorem large_row_weighted_derivative_sum_lt
    {P Q R S T : F2Poly} {e a b c d : ℕ}
    (hT : Irreducible T) (hTM : T.Monic) (he0 : 0 < e)
    (hP0 : P ≠ 0) (hQ0 : Q ≠ 0) (hR0 : R ≠ 0) (hS0 : S ≠ 0)
    (hEqT : geomSum T (2 * e) = P ^ a * Q ^ b * R ^ c * S ^ d) :
    (a - 1) * P.natDegree + (b - 1) * Q.natDegree +
      (c - 1) * R.natDegree + (d - 1) * S.natDegree <
      (2 * e - 1) * T.natDegree := by
  have hPa0 : P ^ (a - 1) ≠ 0 := pow_ne_zero _ hP0
  have hQa0 : Q ^ (b - 1) ≠ 0 := pow_ne_zero _ hQ0
  have hRa0 : R ^ (c - 1) ≠ 0 := pow_ne_zero _ hR0
  have hSa0 : S ^ (d - 1) ≠ 0 := pow_ne_zero _ hS0
  have hdiv := pred_four_pow_dvd_derivative_four_pow P Q R S a b c d
  have hderEq : derivative T * (geomSum T (e - 1)) ^ 2 =
      derivative (P ^ a * Q ^ b * R ^ c * S ^ d) := by
    calc
      derivative T * (geomSum T (e - 1)) ^ 2 =
          derivative (geomSum T (2 * e)) := by
        rw [derivative_geomSum_two_mul_eq_geomSum_pred_sq_mul_derivative T e he0]
        exact mul_comm _ _
      _ = derivative (P ^ a * Q ^ b * R ^ c * S ^ d) := by rw [hEqT]
  have hTder0 : derivative T ≠ 0 := derivative_ne_zero_of_irreducible hT
  have hG0 : geomSum T (e - 1) ≠ 0 := geomSum_ne_zero hT (e - 1)
  have hleft0 : derivative T * (geomSum T (e - 1)) ^ 2 ≠ 0 :=
    mul_ne_zero hTder0 (pow_ne_zero 2 hG0)
  have hdiv' : P ^ (a - 1) * Q ^ (b - 1) * R ^ (c - 1) * S ^ (d - 1) ∣
      derivative T * (geomSum T (e - 1)) ^ 2 := by
    rw [hderEq]
    exact hdiv
  have hdegLe := natDegree_le_of_dvd hdiv' hleft0
  have hdegLeft : natDegree
      (P ^ (a - 1) * Q ^ (b - 1) * R ^ (c - 1) * S ^ (d - 1)) =
      (a - 1) * P.natDegree + (b - 1) * Q.natDegree +
        (c - 1) * R.natDegree + (d - 1) * S.natDegree := by
    rw [show P ^ (a - 1) * Q ^ (b - 1) * R ^ (c - 1) * S ^ (d - 1) =
      P ^ (a - 1) * (Q ^ (b - 1) * (R ^ (c - 1) * S ^ (d - 1))) by ring,
      natDegree_mul hPa0 (mul_ne_zero hQa0 (mul_ne_zero hRa0 hSa0)),
      natDegree_mul hQa0 (mul_ne_zero hRa0 hSa0),
      natDegree_mul hRa0 hSa0,
      natDegree_pow, natDegree_pow, natDegree_pow, natDegree_pow]
    ring
  have hTpos := natDegree_pos_of_monic_irreducible hT hTM
  have hTderLt : (derivative T).natDegree < T.natDegree :=
    natDegree_derivative_lt (Nat.ne_of_gt hTpos)
  have hGdeg : (geomSum T (e - 1)).natDegree = (e - 1) * T.natDegree :=
    natDegree_geomSum hT hTM (e - 1)
  have hdegRight : (derivative T * (geomSum T (e - 1)) ^ 2).natDegree <
      (2 * e - 1) * T.natDegree := by
    calc
      (derivative T * (geomSum T (e - 1)) ^ 2).natDegree =
          (derivative T).natDegree + 2 * ((e - 1) * T.natDegree) := by
        rw [natDegree_mul hTder0 (pow_ne_zero 2 hG0), natDegree_pow, hGdeg]
      _ < T.natDegree + 2 * ((e - 1) * T.natDegree) :=
        Nat.add_lt_add_right hTderLt _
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

/-- 次数守恒与导数间隙给出最大点次数的上界 `t<2δ+r+s`。 -/
theorem large_row_degree_lt_two_min_add_other
    {P Q R S T : F2Poly} {e a b c d : ℕ}
    (hP : Irreducible P) (hPM : P.Monic) (he0 : 0 < e)
    (hPQdeg : Q.natDegree = P.natDegree)
    (hdegT : 2 * e * T.natDegree =
      a * P.natDegree + b * Q.natDegree + c * R.natDegree + d * S.natDegree)
    (hder : (a - 1) * P.natDegree + (b - 1) * Q.natDegree +
      (c - 1) * R.natDegree + (d - 1) * S.natDegree <
      (2 * e - 1) * T.natDegree) :
    T.natDegree < 2 * P.natDegree + R.natDegree + S.natDegree := by
  have hδ : 0 < P.natDegree := natDegree_pos_of_monic_irreducible hP hPM
  rw [hPQdeg] at hdegT hder
  have hcover : a * P.natDegree + b * P.natDegree + c * R.natDegree + d * S.natDegree ≤
      (a - 1) * P.natDegree + (b - 1) * P.natDegree +
        (c - 1) * R.natDegree + (d - 1) * S.natDegree +
        2 * P.natDegree + R.natDegree + S.natDegree := by
    have ha : a * P.natDegree ≤ (a - 1) * P.natDegree + P.natDegree := by
      by_cases ha0 : a = 0
      · subst a; simp
      · have ha1 : 1 ≤ a := by omega
        exact le_of_eq (by nth_rewrite 1 [← Nat.sub_add_cancel ha1]; rw [Nat.add_mul, Nat.one_mul])
    have hb : b * P.natDegree ≤ (b - 1) * P.natDegree + P.natDegree := by
      by_cases hb0 : b = 0
      · subst b; simp
      · have hb1 : 1 ≤ b := by omega
        exact le_of_eq (by nth_rewrite 1 [← Nat.sub_add_cancel hb1]; rw [Nat.add_mul, Nat.one_mul])
    have hc : c * R.natDegree ≤ (c - 1) * R.natDegree + R.natDegree := by
      by_cases hc0 : c = 0
      · subst c; simp
      · have hc1 : 1 ≤ c := by omega
        exact le_of_eq (by nth_rewrite 1 [← Nat.sub_add_cancel hc1]; rw [Nat.add_mul, Nat.one_mul])
    have hd : d * S.natDegree ≤ (d - 1) * S.natDegree + S.natDegree := by
      by_cases hd0 : d = 0
      · subst d; simp
      · have hd1 : 1 ≤ d := by omega
        exact le_of_eq (by nth_rewrite 1 [← Nat.sub_add_cancel hd1]; rw [Nat.add_mul, Nat.one_mul])
    omega
  have hmain : 2 * e * T.natDegree <
      (2 * e - 1) * T.natDegree + 2 * P.natDegree + R.natDegree + S.natDegree := by
    rw [hdegT]
    have hder' := Nat.add_lt_add_right hder (2 * P.natDegree + R.natDegree + S.natDegree)
    have hcover' : a * P.natDegree + b * P.natDegree + c * R.natDegree + d * S.natDegree ≤
        ((a - 1) * P.natDegree + (b - 1) * P.natDegree +
          (c - 1) * R.natDegree + (d - 1) * S.natDegree) +
          (2 * P.natDegree + R.natDegree + S.natDegree) := by
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hcover
    have hder'' : ((a - 1) * P.natDegree + (b - 1) * P.natDegree +
        (c - 1) * R.natDegree + (d - 1) * S.natDegree) +
        (2 * P.natDegree + R.natDegree + S.natDegree) <
        (2 * e - 1) * T.natDegree + 2 * P.natDegree + R.natDegree + S.natDegree := by
      calc
        _ < (2 * e - 1) * T.natDegree +
            (2 * P.natDegree + R.natDegree + S.natDegree) := hder'
        _ = _ := by ring
    exact lt_of_le_of_lt hcover' hder''
  have heq : 2 * e * T.natDegree =
      (2 * e - 1) * T.natDegree + T.natDegree := by
    cases e with
    | zero => omega
    | succ n =>
      have he : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
      rw [he]
      ring
  rw [heq] at hmain
  omega

end

end FormalDerivativeSylvester
