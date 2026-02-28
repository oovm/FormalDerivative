import FormalDerivativeSchanuel.Positive.CarlitzSchanuelG

/-!
# 一般素数幂 `q`：`n = 1` 的 Carlitz 型 Schanuel 目标（25 号 · 「验收按所有 q」）

补齐 `n` 元框架的 `n = 1` 情形：

* 登记 `CarlitzSchanuelOneG`：`z ≠ 0` ⇒ `trdeg_k k(z, e_C z) ≥ 1`；
* **代数值情形**：若 `e_C(z) ∈ k`，由 `CarlitzLogCriterionG`（`n = 1`）得
  `z` 在 `k` 上代数独立（即超越），于是 `trdeg ≥ 1`。

注意：`e_C(z) ∈ k` 且 `z ≠ 0` 时判据给出 `z` 超越；指数值非代数的情形与混合情形一样
仍开放（`n = 1` 的 `z ∈ k` 且 `e_C z` 超越的平凡情形由 trdeg 单调性覆盖）。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace OmegaGen

open Cardinal

variable (F : Type*) [Field F] [Fintype F]
variable (p f : ℕ) [Fact (Nat.Prime p)] [CharP F p]

/-- **`n = 1` 的 Carlitz 型 Schanuel 目标**：
`z ≠ 0` ⇒ `k(z, e_C z)` 在 `k` 上的超越次数 ≥ `1`。 -/
def CarlitzSchanuelOneG : Prop :=
  ∀ z : LaurentSeries F, z ≠ 0 →
    1 ≤ Algebra.trdeg (KAdjoinG F)
      ↥(IntermediateField.adjoin (KAdjoinG F) ({z, expCarlitzEvalG F z} : Set (LaurentSeries F)))

/-- `Fin 1` 向量的值域是单元集。 -/
theorem range_fin_one_vec (z : LaurentSeries F) :
    Set.range (![z] : Fin 1 → LaurentSeries F) = {z} := by
  ext w
  simp [Set.mem_range, Fin.exists_fin_one] <;> tauto

/-- **`n = 1` 目标由 `n` 元目标推出**：`Fin 1` 的值域为单元集，
故 `{z, e_C z} = range ![z] ∪ range (e_C ∘ ![z])`。 -/
theorem carlitzSchanuelOneG_of_CarlitzSchanuelG (h : CarlitzSchanuelG F) :
    CarlitzSchanuelOneG F := by
  intro z hz
  have hlin : LinearIndependent (KAdjoinG F) (![z] : Fin 1 → LaurentSeries F) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : (g 0 : LaurentSeries F) * z = 0 := by
      simpa [Fin.sum_univ_one, IntermediateField.smul_def, smul_eq_mul] using hg
    intro i
    fin_cases i
    exact Subtype.ext ((mul_eq_zero.mp hg').resolve_right hz)
  have h1 := h 1 (![z] : Fin 1 → LaurentSeries F) hlin
  have hset : ({z, expCarlitzEvalG F z} : Set (LaurentSeries F))
      = Set.range (![z] : Fin 1 → LaurentSeries F)
        ∪ Set.range (fun i : Fin 1 => expCarlitzEvalG F (![z] i)) := by
    rw [range_fin_one_vec F z]
    ext w
    simp [Set.mem_range, Fin.exists_fin_one] <;> tauto
  rw [hset]
  exact h1

/-- **`n = 1` 代数值情形**：`e_C(z) ∈ k`、`z ≠ 0` 时 `trdeg_k k(z, e_C z) ≥ 1`。 -/
theorem carlitzSchanuelOneOfAlgebraicValue_G (h : CarlitzLogCriterionG F)
    {z : LaurentSeries F} (hz : z ≠ 0) (he : expCarlitzEvalG F z ∈ KAdjoinG F) :
    1 ≤ Algebra.trdeg (KAdjoinG F)
      ↥(IntermediateField.adjoin (KAdjoinG F) ({z, expCarlitzEvalG F z} : Set (LaurentSeries F))) := by
  have hlin : LinearIndependent (KAdjoinG F) ![z] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : (g 0 : LaurentSeries F) * z = 0 := by
      simpa [Fin.sum_univ_one, IntermediateField.smul_def, smul_eq_mul] using hg
    intro i
    fin_cases i
    exact Subtype.ext ((mul_eq_zero.mp hg').resolve_right hz)
  have hind : AlgebraicIndependent (KAdjoinG F) ![z] := by
    refine h 1 ![z] ?_ hlin
    intro i
    fin_cases i
    simpa using he
  have h1 : (1 : Cardinal) ≤ Algebra.trdeg (KAdjoinG F)
      ↥(IntermediateField.adjoin (KAdjoinG F) (Set.range (![z] : Fin 1 → LaurentSeries F))) :=
    card_le_trdeg_adjoin_range_G F hind
  have hle : IntermediateField.adjoin (KAdjoinG F)
        (Set.range (![z] : Fin 1 → LaurentSeries F))
      ≤ IntermediateField.adjoin (KAdjoinG F)
        ({z, expCarlitzEvalG F z} : Set (LaurentSeries F)) := by
    rw [range_fin_one_vec F z, IntermediateField.adjoin_le_iff]
    intro w hw
    simp only [Set.mem_singleton_iff] at hw
    rw [hw]
    exact IntermediateField.subset_adjoin _ _ (by simp)
  exact h1.trans (trdeg_le_of_injective (IntermediateField.inclusion hle)
    (IntermediateField.inclusion_injective hle))

/-- **`n = 1` 目标的对数实例 `λ₁`**（条件于判据）：`e_C(λ₁) = u ∈ k` 且 `λ₁ ≠ 0`。 -/
theorem carlitzSchanuelOne_lamG₁ (hf : 1 ≤ f)
    (hcard : Fintype.card F = p ^ f) (h : CarlitzLogCriterionG F) :
    1 ≤ Algebra.trdeg (KAdjoinG F)
      ↥(IntermediateField.adjoin (KAdjoinG F)
        ({lamG₁ F, expCarlitzEvalG F (lamG₁ F)} : Set (LaurentSeries F))) := by
  have hz : lamG₁ F ≠ 0 := by
    intro h0
    have hu : uG F = 0 := by
      rw [← expCarlitzEvalG_lamG₁ F p f hf hcard, h0, expCarlitzEvalG_zero]
    exact uG_ne_zero F hu
  have he : expCarlitzEvalG F (lamG₁ F) ∈ KAdjoinG F := by
    rw [expCarlitzEvalG_lamG₁ F p f hf hcard]
    exact uG_mem_adjoin F
  exact carlitzSchanuelOneOfAlgebraicValue_G F (z := lamG₁ F) h hz he

/-- **`n = 1` 目标的对数实例 `λ₂`**（条件于判据）：`e_C(λ₂) = w ∈ k` 且 `λ₂ ≠ 0`。 -/
theorem carlitzSchanuelOne_lamG₂ (hf : 1 ≤ f)
    (hcard : Fintype.card F = p ^ f) (h : CarlitzLogCriterionG F) :
    1 ≤ Algebra.trdeg (KAdjoinG F)
      ↥(IntermediateField.adjoin (KAdjoinG F)
        ({lamG₂ F, expCarlitzEvalG F (lamG₂ F)} : Set (LaurentSeries F))) := by
  have hz : lamG₂ F ≠ 0 := by
    intro h0
    have hw : wG (F := F) = 0 := by
      rw [← expCarlitzEvalG_lamG₂ F p f hf hcard, h0, expCarlitzEvalG_zero]
    exact wG_ne_zero (F := F) hw
  have he : expCarlitzEvalG F (lamG₂ F) ∈ KAdjoinG F := by
    rw [expCarlitzEvalG_lamG₂ F p f hf hcard]
    exact wG_mem_adjoin F
  exact carlitzSchanuelOneOfAlgebraicValue_G F (z := lamG₂ F) h hz he

end OmegaGen
end Positive
end FormalDerivativeSchanuel
