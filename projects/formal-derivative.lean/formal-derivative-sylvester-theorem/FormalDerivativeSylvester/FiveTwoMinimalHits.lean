import FormalDerivativeSylvester.CanadaySquareBound

/-!
# 两最小度配置中最大点的入射命中

若源素数 `X` 的次数不超过目标 `T`，则 `T²∤σ(X,2n)`。因此 `T` 在每个
源行右侧的指数至多一。取 `T` 为 `R,S,T` 中次数最大者，四个源行都满足
这一条件。最大点的指数守恒 `2e=e1+e2+e3+e4` 于是只允许 `e=1` 或 `e=2`；
`e=2` 时四行全部命中，`e=1` 时恰有两行命中。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

/-- 源次数不超过目标次数时，目标在局部几何和中的指数至多一。 -/
theorem incoming_exp_le_one_of_source_degree_le
    {X T C : F2Poly} {n z : ℕ}
    (hX : Irreducible X) (hXM : X.Monic)
    (hT : Irreducible T) (hTM : T.Monic)
    (hXT : X ≠ T) (hn : 0 < n)
    (hdeg : X.natDegree ≤ T.natDegree)
    (hEq : geomSum X (2 * n) = T ^ z * C) : z ≤ 1 := by
  by_contra hz
  have hz2 : 1 < z := by omega
  have hcan := natDegree_gt_two_of_pow_mul_eq_geomSum_two_mul
    hX hXM hT hTM hXT hn hz2 hEq
  omega

/-- 四个二进制指数和为二的六种位置。 -/
theorem two_hit_patterns_of_four
    {e1 e2 e3 e4 : ℕ}
    (h1 : e1 ≤ 1) (h2 : e2 ≤ 1) (h3 : e3 ≤ 1) (h4 : e4 ≤ 1)
    (hsum : e1 + e2 + e3 + e4 = 2) :
    (e1 = 1 ∧ e2 = 1 ∧ e3 = 0 ∧ e4 = 0) ∨
    (e1 = 1 ∧ e3 = 1 ∧ e2 = 0 ∧ e4 = 0) ∨
    (e1 = 1 ∧ e4 = 1 ∧ e2 = 0 ∧ e3 = 0) ∨
    (e2 = 1 ∧ e3 = 1 ∧ e1 = 0 ∧ e4 = 0) ∨
    (e2 = 1 ∧ e4 = 1 ∧ e1 = 0 ∧ e3 = 0) ∨
    (e3 = 1 ∧ e4 = 1 ∧ e1 = 0 ∧ e2 = 0) := by
  omega

/-- 最大点 `T` 的入射指数分类。 -/
theorem largest_row_incoming_classification
    {P Q R S T : F2Poly}
    {a b c d e b1 c1 d1 e1 a2 c2 d2 e2 a3 b3 d3 e3 a4 b4 c4 e4 : ℕ}
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hR : Irreducible R) (hRM : R.Monic)
    (hS : Irreducible S) (hSM : S.Monic)
    (hT : Irreducible T) (hTM : T.Monic)
    (hPT : P ≠ T) (hQT : Q ≠ T) (hRT : R ≠ T) (hST : S ≠ T)
    (hPdeg : P.natDegree ≤ T.natDegree) (hQdeg : Q.natDegree ≤ T.natDegree)
    (hRdeg : R.natDegree ≤ T.natDegree) (hSdeg : S.natDegree ≤ T.natDegree)
    (ha0 : 0 < a) (hb0 : 0 < b) (hc0 : 0 < c) (hd0 : 0 < d) (he0 : 0 < e)
    (hconsT : 2 * e = e1 + e2 + e3 + e4)
    (hEqP : geomSum P (2 * a) = Q ^ b1 * R ^ c1 * S ^ d1 * T ^ e1)
    (hEqQ : geomSum Q (2 * b) = P ^ a2 * R ^ c2 * S ^ d2 * T ^ e2)
    (hEqR : geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S ^ d3 * T ^ e3)
    (hEqS : geomSum S (2 * d) = P ^ a4 * Q ^ b4 * R ^ c4 * T ^ e4) :
    e = 1 ∨ e = 2 := by
  have hEqP' : geomSum P (2 * a) = T ^ e1 * (Q ^ b1 * R ^ c1 * S ^ d1) := by
    rw [hEqP]; ring
  have he1 : e1 ≤ 1 :=
    incoming_exp_le_one_of_source_degree_le (C := Q ^ b1 * R ^ c1 * S ^ d1)
      hP hPM hT hTM hPT ha0 hPdeg hEqP'
  have hEqQ' : geomSum Q (2 * b) = T ^ e2 * (P ^ a2 * R ^ c2 * S ^ d2) := by
    rw [hEqQ]; ring
  have he2 : e2 ≤ 1 :=
    incoming_exp_le_one_of_source_degree_le (C := P ^ a2 * R ^ c2 * S ^ d2)
      hQ hQM hT hTM hQT hb0 hQdeg hEqQ'
  have hEqR' : geomSum R (2 * c) = T ^ e3 * (P ^ a3 * Q ^ b3 * S ^ d3) := by
    rw [hEqR]; ring
  have he3 : e3 ≤ 1 :=
    incoming_exp_le_one_of_source_degree_le (C := P ^ a3 * Q ^ b3 * S ^ d3)
      hR hRM hT hTM hRT hc0 hRdeg hEqR'
  have hEqS' : geomSum S (2 * d) = T ^ e4 * (P ^ a4 * Q ^ b4 * R ^ c4) := by
    rw [hEqS]; ring
  have he4 : e4 ≤ 1 :=
    incoming_exp_le_one_of_source_degree_le (C := P ^ a4 * Q ^ b4 * R ^ c4)
      hS hSM hT hTM hST hd0 hSdeg hEqS'
  omega

/-- `e=2` 时四个入射指数全为一。 -/
theorem all_incoming_eq_one_of_e_two
    {e e1 e2 e3 e4 : ℕ} (he : e = 2)
    (h1 : e1 ≤ 1) (h2 : e2 ≤ 1) (h3 : e3 ≤ 1) (h4 : e4 ≤ 1)
    (hconsT : 2 * e = e1 + e2 + e3 + e4) :
    e1 = 1 ∧ e2 = 1 ∧ e3 = 1 ∧ e4 = 1 := by
  omega

end

end FormalDerivativeSylvester
