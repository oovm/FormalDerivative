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
      ↥(IntermediateField.adjoin (KAdjoinG F) (Set.range z)) := by
  have hinj : Function.Injective z := h.injective
  let A : IntermediateField (KAdjoinG F) (LaurentSeries F) :=
    IntermediateField.adjoin (KAdjoinG F) (Set.range z)
  let v : Fin n → A := fun i =>
    ⟨z i, IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)⟩
  have hv_inj : Function.Injective v := by
    intro i j hij
    exact hinj (congrArg Subtype.val hij)
  have hcomp : AlgebraicIndependent (KAdjoinG F)
      ((fun j : ↥(Set.range v) => (j : LaurentSeries F)) ∘ (Equiv.ofInjective v hv_inj)) := by
    convert h using 1
    funext i
    simp [v, Equiv.ofInjective]
  have hs' : AlgebraicIndependent (KAdjoinG F)
      (fun j : ↥(Set.range v) => (j : LaurentSeries F)) :=
    (algebraicIndependent_equiv (Equiv.ofInjective v hv_inj)).mp hcomp
  have hs : AlgebraicIndepOn (KAdjoinG F) id (Set.range v) :=
    AlgebraicIndependent.of_comp (IntermediateField.val A) hs'
  have h2 : (n : Cardinal) ≤ Cardinal.mk ↥(Set.range v) := by
    have hinj' : Function.Injective
        (fun i : Fin n => (⟨v i, Set.mem_range_self i⟩ : ↥(Set.range v))) := by
      intro i j hij
      exact hv_inj (Subtype.ext_iff.mp hij)
    have hle := Cardinal.lift_mk_le_lift_mk_of_injective hinj'
    rwa [Cardinal.lift_uzero] at hle
  obtain ⟨t, hst, ht⟩ := exists_isTranscendenceBasis_superset hs
  have h1 : Cardinal.mk ↥(Set.range v) ≤ Cardinal.mk ↥t := Cardinal.mk_le_mk_of_subset hst
  have h3 : Cardinal.mk ↥t = Algebra.trdeg (KAdjoinG F) ↥A :=
    IsTranscendenceBasis.cardinalMk_eq_trdeg ht
  rw [← h3]
  exact le_trans h2 h1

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
  refine h.trans (trdeg_adjoin_le_adjoin_of_subset_G F ?_)
  intro x hx
  exact Or.inl hx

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
