import FormalDerivativeSchanuel.FieldTrdeg
import FormalDerivativeSchanuel.Positive.CarlitzSchanuelBinaryG

/-!
# 一般素数幂 `q = p^f`：`n` 元 Carlitz 型 Schanuel 框架（25 号 · 「验收按所有 q」）

把二元框架推广到任意 `n`：

* `card_le_trdeg_adjoin_range_G`：`k` 上代数独立的 `n` 个元素生成的域超越次数 ≥ `n`
  （通过把它们嵌入生成域、扩成超越基并比较基数，基数比较用 `Cardinal.lift` 处理宇宙）；
* 登记 `CarlitzSchanuelG`（`n` 元目标）：`k`-线性无关的任意 `z_1,…,z_n`，
  `k(z_i, e_C z_i)` 的超越次数 ≥ `n`；
* **代数值情形**：`e_C(z_i) ∈ k` 时由 `CarlitzLogCriterionG` 得 `z_i` 代数独立，
  从而目标不等式成立；
* `carlitzSchanuel_conclusion_of_trdeg_G`：若 `z_i` 已代数独立，则目标不等式自动成立。

这覆盖研究地图「全 Carlitz 点值命题」在代数指数值下的全部 `n`；剩余情形为
指数值非代数的混合情形（二元版见 `CarlitzSchanuelMixedG`）。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace OmegaGen

open Cardinal

variable (F : Type*) [Field F] [Fintype F]
variable (p f : ℕ) [Fact (Nat.Prime p)] [CharP F p]

/-! ## 代数独立族的 trdeg 下界 -/

/-- **核心**：`k` 上代数独立的 `n` 个元素生成的域超越次数 ≥ `n`。 -/
theorem card_le_trdeg_adjoin_range_G {n : ℕ} {z : Fin n → LaurentSeries F}
    (h : AlgebraicIndependent (KAdjoinG F) z) :
    (n : Cardinal) ≤ Algebra.trdeg (KAdjoinG F)
      ↥(IntermediateField.adjoin (KAdjoinG F) (Set.range z)) :=
  fin_card_le_trdeg_adjoin_range h

/-! ## `n` 元 Schanuel 目标与代数值情形 -/

/-- **`n` 元 Carlitz 型 Schanuel 目标（一般 `q`）**：

`z_1,…,z_n` 在 `k = F(θ)` 上线性无关 ⇒ `k(z_i, e_C z_i)` 的超越次数 ≥ `n`。 -/
def CarlitzSchanuelG : Prop :=
  ∀ (n : ℕ) (z : Fin n → LaurentSeries F),
    LinearIndependent (KAdjoinG F) z →
    (n : Cardinal) ≤ Algebra.trdeg (KAdjoinG F)
      ↥(IntermediateField.adjoin (KAdjoinG F)
        (Set.range z ∪ Set.range (fun i => expCarlitzEvalG F (z i))))

/-- **代数值情形**：`e_C(z_i) ∈ k` 时 `CarlitzLogCriterionG` 给出 `n` 元 Schanuel 不等式。 -/
theorem carlitzSchanuelOfAlgebraicValues_G (h : CarlitzLogCriterionG F)
    {n : ℕ} {z : Fin n → LaurentSeries F}
    (he : ∀ i, expCarlitzEvalG F (z i) ∈ KAdjoinG F)
    (hlin : LinearIndependent (KAdjoinG F) z) :
    (n : Cardinal) ≤ Algebra.trdeg (KAdjoinG F)
      ↥(IntermediateField.adjoin (KAdjoinG F)
        (Set.range z ∪ Set.range (fun i => expCarlitzEvalG F (z i)))) := by
  have hind : AlgebraicIndependent (KAdjoinG F) z := h n z he hlin
  have hA₀ := card_le_trdeg_adjoin_range_G F hind
  have hle : IntermediateField.adjoin (KAdjoinG F) (Set.range z)
      ≤ IntermediateField.adjoin (KAdjoinG F)
          (Set.range z ∪ Set.range (fun i => expCarlitzEvalG F (z i))) := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    exact IntermediateField.subset_adjoin _ _ (Or.inl hx)
  exact hA₀.trans (trdeg_le_of_injective (IntermediateField.inclusion hle)
    (IntermediateField.inclusion_injective hle))

/-- **约化**：若 `z_i` 已代数独立（生成域超越次数 ≥ `n`），则 `n` 元 Schanuel 不等式成立。 -/
theorem carlitzSchanuel_conclusion_of_trdeg_G {n : ℕ} {z : Fin n → LaurentSeries F}
    (h : (n : Cardinal) ≤ Algebra.trdeg (KAdjoinG F)
      ↥(IntermediateField.adjoin (KAdjoinG F) (Set.range z))) :
    (n : Cardinal) ≤ Algebra.trdeg (KAdjoinG F)
      ↥(IntermediateField.adjoin (KAdjoinG F)
        (Set.range z ∪ Set.range (fun i => expCarlitzEvalG F (z i)))) := by
  exact le_trdeg_adjoin_of_subset (fun x hx => Or.inl hx) h

/-! ## 与二元目标的衔接 -/

/-- `Fin 2` 向量的值域是二元集。 -/
theorem range_fin_two_vec (z₁ z₂ : LaurentSeries F) :
    Set.range (![z₁, z₂] : Fin 2 → LaurentSeries F) = {z₁, z₂} := by
  ext x
  simp [Set.mem_range, Fin.exists_fin_two] <;> tauto

/-- **二元目标由 `n` 元目标推出**。 -/
theorem carlitzSchanuelBinaryG_of_CarlitzSchanuelG (h : CarlitzSchanuelG F) :
    CarlitzSchanuelBinaryG F := by
  intro z₁ z₂ hlin
  have h2 := h 2 ![z₁, z₂] hlin
  have hset : ({z₁, z₂, expCarlitzEvalG F z₁, expCarlitzEvalG F z₂} :
        Set (LaurentSeries F))
      = Set.range (![z₁, z₂] : Fin 2 → LaurentSeries F)
        ∪ Set.range (fun i => expCarlitzEvalG F (![z₁, z₂] i)) := by
    ext x
    simp [Set.mem_range, Fin.exists_fin_two] <;> tauto
  rwa [hset]

end OmegaGen
end Positive
end FormalDerivativeSchanuel
