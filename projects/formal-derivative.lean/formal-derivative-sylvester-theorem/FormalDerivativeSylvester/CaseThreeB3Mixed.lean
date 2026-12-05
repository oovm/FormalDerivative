import FormalDerivativeSylvester.CaseThreeBranchClassification

/-!
# Case 3B3c/3B3d 的混合 `c1≠c2` 次数关系

B3c：`c1=1,c2=0`，P 行比 Q 行多一个 `R` 因子，故
`2aδ=δ+D+2bδ`，即 `D=2(a-b)δ-δ`。
B3d：`c1=0,c2=1`，Q 行多一个 `R` 因子，故
`2aδ=δ+2bδ+D`，得到 `E=(2a-1)δ`、`D+E=2bδ` 与 `a≤b`。
本文件只记录这些直接次数恒等式及符号约束，
不声称单独由它们排除两个分支。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

/-- B3c (`c1=1,c2=0`) 的次数关系。 -/
theorem case3B3c_degree_relation
    {δ D E a b : ℕ} (hδ : 0 < δ) (hδD : δ < D)
    (hPdeg : 2 * a * δ = δ + D + E)
    (hQdeg : 2 * b * δ = E) :
    D + E = (2 * a - 1) * δ ∧ E = 2 * b * δ ∧ b < a := by
  have hE : E = 2 * b * δ := hQdeg.symm
  have hDE : D + E = (2 * a - 1) * δ := by
    have haPos : 0 < a := by
      by_contra ha0
      have ha : a = 0 := by omega
      rw [ha, Nat.zero_mul] at hPdeg
      omega
    have haForm : 2 * a = (2 * a - 1) + 1 := by omega
    rw [haForm, Nat.add_mul, Nat.one_mul] at hPdeg
    omega
  have hba : b < a := by
    have hDpos : 0 < D := by omega
    have hltE : E < (2 * a - 1) * δ := by
      rw [← hDE]
      exact Nat.lt_add_of_pos_left hDpos
    rw [hE] at hltE
    have hlt : 2 * b < 2 * a - 1 := (Nat.mul_lt_mul_right hδ).mp hltE
    omega
  exact ⟨hDE, hE, hba⟩

/-- B3d (`c1=0,c2=1`) 的次数关系。 -/
theorem case3B3d_degree_relation
    {δ D E a b : ℕ} (hδ : 0 < δ) (hδD : δ < D)
    (hPdeg : 2 * a * δ = δ + E)
    (hQdeg : 2 * b * δ = D + E) :
    E = (2 * a - 1) * δ ∧ D + E = 2 * b * δ ∧ a ≤ b := by
  have haPos : 0 < a := by
    by_contra ha0
    have ha : a = 0 := by omega
    rw [ha, Nat.zero_mul] at hPdeg
    omega
  have hE : E = (2 * a - 1) * δ := by
    have haForm : 2 * a = (2 * a - 1) + 1 := by omega
    rw [haForm, Nat.add_mul, Nat.one_mul] at hPdeg
    omega
  have hDE : D + E = 2 * b * δ := hQdeg.symm
  have hab : a ≤ b := by
    have hDpos : 0 < D := by omega
    have hltE : E < 2 * b * δ := by
      rw [← hDE]
      exact Nat.lt_add_of_pos_left hDpos
    rw [hE] at hltE
    have hlt : 2 * a - 1 < 2 * b := (Nat.mul_lt_mul_right hδ).mp hltE
    omega
  exact ⟨hE, hDE, hab⟩

end

end FormalDerivativeSylvester
