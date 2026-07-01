import FormalDerivativeSylvester.CaseThreeExponents
import FormalDerivativeSylvester.FourLocalSystem

/-!
# Case 3 的二进制分支入口

`P,Q` 两行的平方因子排斥给出 `b1,c1,d1,a2,c2,d2≤1`。
因而 `(b1,a2,c2)` 只有文献列出的八种组合。
此外，公共守恒 `d1+d2+d3=2` 与 `d3≤1` 说明：

* 3A（`d3>0`）必为 `d3=1`、`d1+d2=1`；
* 3B（`d3=0`）必为 `d1=d2=1`。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

variable {P Q R S : F2Poly} {a b : ℕ}
variable {b1 c1 d1 a2 c2 d2 : ℕ}

/-- Case 3 前两行右侧指数的统一上界。 -/
theorem case3_P_Q_exponent_bounds
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hR : Irreducible R) (hRM : R.Monic)
    (hS : Irreducible S) (hSM : S.Monic)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hPS : P ≠ S)
    (hQR : Q ≠ R) (hQS : Q ≠ S)
    (hPQdeg : P.natDegree = Q.natDegree)
    (hPRlt : P.natDegree < R.natDegree)
    (hRSlt : R.natDegree < S.natDegree)
    (ha0 : 0 < a) (hb0 : 0 < b)
    (hEqP : geomSum P (2 * a) = Q ^ b1 * R ^ c1 * S ^ d1)
    (hEqQ : geomSum Q (2 * b) = P ^ a2 * R ^ c2 * S ^ d2) :
    b1 ≤ 1 ∧ c1 ≤ 1 ∧ d1 ≤ 1 ∧ a2 ≤ 1 ∧ c2 ≤ 1 ∧ d2 ≤ 1 := by
  have hPbound := exponent_le_one_of_geomSum_eq_three_pow_degree_le
    hP hPM hQ hQM hR hRM hS hSM hPQ hPR hPS
    hPQdeg.le hPRlt.le (by omega) (by omega) hEqP
  have hQRle : Q.natDegree ≤ R.natDegree := by omega
  have hQSle : Q.natDegree ≤ S.natDegree := by omega
  have hQbound := exponent_le_one_of_geomSum_eq_three_pow_degree_le
    hQ hQM hP hPM hR hRM hS hSM
    (fun h => hPQ h.symm) hQR hQS
    hPQdeg.symm.le hQRle hQSle (by omega) hEqQ
  exact ⟨hPbound.1, hPbound.2.1, hPbound.2.2,
    hQbound.1, hQbound.2.1, hQbound.2.2⟩

/-- 八个 `(b1,a2,c2)` 二进制组合的完全分类。 -/
theorem case3_binary_triple_classification
    (hb1 : b1 ≤ 1) (ha2 : a2 ≤ 1) (hc2 : c2 ≤ 1) :
    (b1 = 0 ∧ a2 = 0 ∧ c2 = 0) ∨
    (b1 = 0 ∧ a2 = 0 ∧ c2 = 1) ∨
    (b1 = 1 ∧ a2 = 1 ∧ c2 = 0) ∨
    (b1 = 1 ∧ a2 = 1 ∧ c2 = 1) ∨
    (b1 = 0 ∧ a2 = 1 ∧ c2 = 0) ∨
    (b1 = 0 ∧ a2 = 1 ∧ c2 = 1) ∨
    (b1 = 1 ∧ a2 = 0 ∧ c2 = 0) ∨
    (b1 = 1 ∧ a2 = 0 ∧ c2 = 1) := by
  have hb : b1 = 0 ∨ b1 = 1 := by omega
  have ha : a2 = 0 ∨ a2 = 1 := by omega
  have hc : c2 = 0 ∨ c2 = 1 := by omega
  rcases hb with rfl | rfl <;> rcases ha with rfl | rfl <;>
    rcases hc with rfl | rfl <;> simp

/-- 3A 的 `d3>0` 分支必有 `d3=1`、`d1+d2=1`。 -/
theorem case3A_d3_eq_one
    {d3 : ℕ} (hd3pos : 0 < d3) (hd3le : d3 ≤ 1)
    (hdsum : d1 + d2 + d3 = 2) : d3 = 1 ∧ d1 + d2 = 1 := by
  constructor <;> omega

/-- 3B 的 `d3=0` 分支必有 `d1=d2=1`。 -/
theorem case3B_d3_eq_zero
    {d3 : ℕ} (hd3 : d3 = 0) (hd1 : d1 ≤ 1) (hd2 : d2 ≤ 1)
    (hdsum : d1 + d2 + d3 = 2) : d1 = 1 ∧ d2 = 1 := by
  constructor <;> omega

variable {P Q R S : F2Poly} {a b c d : ℕ}
variable {hF : P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c) * S ^ (2 * d)) ≠ 0}
variable {b1 c1 d1 a2 c2 d2 a3 b3 d3 a4 b4 c4 : ℕ}

/-- Case 3 的公共 `d=1`、`d1+d2+d3=2` 与前两行指数上界。 -/
theorem case3_common_branch_data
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
    (hEqP : geomSum P (2 * a) = Q ^ b1 * R ^ c1 * S ^ d1)
    (hEqQ : geomSum Q (2 * b) = P ^ a2 * R ^ c2 * S ^ d2)
    (hEqR : geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S ^ d3) :
    d = 1 ∧ d1 + d2 + d3 = 2 ∧ d3 ≤ 1 ∧
      b1 ≤ 1 ∧ c1 ≤ 1 ∧ d1 ≤ 1 ∧ a2 ≤ 1 ∧ c2 ≤ 1 ∧ d2 ≤ 1 := by
  obtain ⟨hd, hdsum, hd1le, hd2le, hd3le⟩ := case3_d_eq_one
    hPerfect hP hPM hQ hQM hR hRM hS hSM
    hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt
    ha0 hb0 hc0 hd0 hEqP hEqQ hEqR
  have hbounds := case3_P_Q_exponent_bounds
    hP hPM hQ hQM hR hRM hS hSM hPQ hPR hPS hQR hQS
    hPQdeg hPRlt hRSlt ha0 hb0 hEqP hEqQ
  exact ⟨hd, hdsum, hd3le, hbounds.1, hbounds.2.1, hbounds.2.2.1,
    hbounds.2.2.2.1, hbounds.2.2.2.2.1, hbounds.2.2.2.2.2⟩

/-- 仅 P/Q/R 三行的次数方程，适用于不需要 S 行的奇偶矛盾。 -/
theorem three_natDegree_equations_of_local_eq
    {P Q R S : F2Poly} {a b c : ℕ}
    {b1 c1 d1 a2 c2 d2 a3 b3 d3 : ℕ}
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hR : Irreducible R) (hRM : R.Monic) (hS : Irreducible S)
    (hPQdeg : P.natDegree = Q.natDegree)
    (hEqP : geomSum P (2 * a) = Q ^ b1 * R ^ c1 * S ^ d1)
    (hEqQ : geomSum Q (2 * b) = P ^ a2 * R ^ c2 * S ^ d2)
    (hEqR : geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S ^ d3) :
    (2 * a) * P.natDegree = b1 * P.natDegree + c1 * R.natDegree + d1 * S.natDegree ∧
      (2 * b) * P.natDegree = a2 * P.natDegree + c2 * R.natDegree + d2 * S.natDegree ∧
      (2 * c) * R.natDegree = a3 * P.natDegree + b3 * P.natDegree + d3 * S.natDegree := by
  have hdegP := geomSum_eq_three_pow_natDegree hP hPM hQ hR hS hEqP
  have hdegQ := geomSum_eq_three_pow_natDegree hQ hQM hP hR hS hEqQ
  have hdegR := geomSum_eq_three_pow_natDegree hR hRM hP hQ hS hEqR
  rw [← hPQdeg] at hdegP hdegQ hdegR
  exact ⟨hdegP, hdegQ, hdegR⟩

end

end FormalDerivativeSylvester
