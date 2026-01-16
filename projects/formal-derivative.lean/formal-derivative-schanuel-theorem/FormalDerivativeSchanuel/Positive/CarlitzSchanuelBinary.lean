import FormalDerivativeSchanuel.Positive.CarlitzBinaryAlgebraicIndependent

/-!
# 二元 Carlitz 型 Schanuel 目标与代数值情形（25 号 · 第 3 步·二元实例，q = 2）

按研究地图「指数值任意」二元题，登记

`CarlitzSchanuelBinary`：对 `k = F₂(θ)` 上线性无关的任意 `z₁, z₂ ∈ k∞`，
四个元素 `z₁, z₂, e_C(z₁), e_C(z₂)` 在 `k` 上生成域的超越次数 ≥ 2。

本块先交付可证部分——**代数值情形**：若 `e_C(z_i) ∈ k`，则由 `CarlitzLogCriterion`
得 `z₁, z₂` 代数独立，进而其生成域超越次数为 2；再把域扩张到含两个指数值的
四元素生成域（`e_C(z_i) ∈ k` 时扩张不变），得到目标不等式的代数值实例。

核心工具：`two_le_trdeg_adjoin_pair`——`k` 上代数独立的两元素生成域的超越次数 ≥ 2
（用 `exists_isTranscendenceBasis_superset` 把二元独立集扩成超越基，再比较基数）。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace Omega

open Cardinal

/-- **二元 Carlitz 型 Schanuel 目标（指数值任意）**：

`z₁, z₂` 在 `k = F₂(θ)` 上线性无关 ⇒ `k(z₁, z₂, e_C z₁, e_C z₂)` 在 `k` 上的超越次数 ≥ 2。 -/
def CarlitzSchanuelBinary : Prop :=
  ∀ z₁ z₂ : KInf, LinearIndependent KAdjoin ![z₁, z₂] →
    2 ≤ Algebra.trdeg KAdjoin
      ↥(IntermediateField.adjoin KAdjoin
        ({z₁, z₂, expCarlitzEval z₁, expCarlitzEval z₂} : Set KInf))

/-- **核心**：`k` 上代数独立的两元素生成域的超越次数 ≥ 2。 -/
theorem two_le_trdeg_adjoin_pair {z₁ z₂ : KInf}
    (h : AlgebraicIndependent KAdjoin ![z₁, z₂]) :
    2 ≤ Algebra.trdeg KAdjoin ↥(IntermediateField.adjoin KAdjoin ({z₁, z₂} : Set KInf)) := by
  have hz : z₁ ≠ z₂ := by
    intro heq
    have hlin := h.linearIndependent
    rw [linearIndependent_fin2] at hlin
    exact hlin.2 1 (by simp [heq])
  let A : IntermediateField KAdjoin KInf :=
    IntermediateField.adjoin KAdjoin ({z₁, z₂} : Set KInf)
  let v : Fin 2 → A := fun i => ⟨![z₁, z₂] i, by
    apply IntermediateField.subset_adjoin
    fin_cases i <;> simp⟩
  have hv_inj : Function.Injective v := by
    intro i j hij
    have hval : ![z₁, z₂] i = ![z₁, z₂] j := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hval hz
    · exact absurd hval.symm hz
    · rfl
  have hcomp : AlgebraicIndependent KAdjoin
      ((fun j : ↥(Set.range v) => (j : KInf)) ∘ (Equiv.ofInjective v hv_inj)) := by
    convert h using 1
    funext i
    simp [v, Equiv.ofInjective]
  have hs' : AlgebraicIndependent KAdjoin (fun j : ↥(Set.range v) => (j : KInf)) :=
    (algebraicIndependent_equiv (Equiv.ofInjective v hv_inj)).mp hcomp
  have hs : AlgebraicIndepOn KAdjoin id (Set.range v) :=
    AlgebraicIndependent.of_comp (IntermediateField.val A) hs'
  have h2 : 2 ≤ Cardinal.mk ↥(Set.range v) := by
    have hinj : Function.Injective
        (fun i : Fin 2 => (⟨v i, Set.mem_range_self i⟩ : ↥(Set.range v))) := by
      intro i j hij
      exact hv_inj (Subtype.ext_iff.mp hij)
    have := Cardinal.mk_le_of_injective hinj
    rwa [Cardinal.mk_fin] at this
  obtain ⟨t, hst, ht⟩ := exists_isTranscendenceBasis_superset hs
  have h1 : Cardinal.mk ↥(Set.range v) ≤ Cardinal.mk ↥t := Cardinal.mk_le_mk_of_subset hst
  have h2' : 2 ≤ Cardinal.mk ↥t := le_trans h2 h1
  have h3 : Cardinal.mk ↥t = Algebra.trdeg KAdjoin ↥A :=
    IsTranscendenceBasis.cardinalMk_eq_trdeg ht
  rwa [← h3]

/-- **代数值情形**：`e_C(z_i) ∈ k` 时 `CarlitzLogCriterion` 给出二元 Schanuel 不等式。 -/
theorem carlitzSchanuelBinaryOfAlgebraicValues (h : CarlitzLogCriterion)
    (z₁ z₂ : KInf) (he₁ : expCarlitzEval z₁ ∈ KAdjoin)
    (he₂ : expCarlitzEval z₂ ∈ KAdjoin) (hlin : LinearIndependent KAdjoin ![z₁, z₂]) :
    2 ≤ Algebra.trdeg KAdjoin
      ↥(IntermediateField.adjoin KAdjoin
        ({z₁, z₂, expCarlitzEval z₁, expCarlitzEval z₂} : Set KInf)) := by
  have hind : AlgebraicIndependent KAdjoin ![z₁, z₂] := by
    refine h 2 ![z₁, z₂] ?_ hlin
    intro i
    fin_cases i
    · simpa using he₁
    · simpa using he₂
  have hA₀ := two_le_trdeg_adjoin_pair hind
  have hle : IntermediateField.adjoin KAdjoin ({z₁, z₂} : Set KInf)
      ≤ IntermediateField.adjoin KAdjoin
          ({z₁, z₂, expCarlitzEval z₁, expCarlitzEval z₂} : Set KInf) := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    apply IntermediateField.subset_adjoin
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    tauto
  exact hA₀.trans (trdeg_le_of_injective (IntermediateField.inclusion hle)
    (IntermediateField.inclusion_injective hle))

/-- **二元实例的超越次数结论**（条件于 Papanikolas 判据）：

`λ₁, λ₂, e_C λ₁, e_C λ₂` 在 `k` 上生成域的超越次数 ≥ 2。 -/
theorem carlitzBinary_trdeg_two_of_criterion (h : CarlitzLogCriterion) :
    2 ≤ Algebra.trdeg KAdjoin
      ↥(IntermediateField.adjoin KAdjoin
        ({logTheta₁, logTheta₂, expCarlitzEval logTheta₁,
          expCarlitzEval logTheta₂} : Set KInf)) := by
  refine carlitzSchanuelBinaryOfAlgebraicValues h _ _
    ?_ ?_ carlitzBinary_linearIndependent_KAdjoin
  · rw [expCarlitzEval_logTheta₁]
    exact uInf_mem_adjoin
  · rw [expCarlitzEval_logTheta₂]
    exact uInf_div_one_add_mem_adjoin

/-- **生成域对扩张的单调性**：`s ⊆ t` ⇒ `trdeg k(s) ≤ trdeg k(t)`。 -/
theorem trdeg_adjoin_le_adjoin_of_subset {s t : Set KInf} (hst : s ⊆ t) :
    Algebra.trdeg KAdjoin ↥(IntermediateField.adjoin KAdjoin s)
      ≤ Algebra.trdeg KAdjoin ↥(IntermediateField.adjoin KAdjoin t) := by
  have hle : IntermediateField.adjoin KAdjoin s ≤ IntermediateField.adjoin KAdjoin t := by
    rw [IntermediateField.adjoin_le_iff]
    exact fun x hx => IntermediateField.subset_adjoin _ _ (hst hx)
  exact trdeg_le_of_injective (IntermediateField.inclusion hle)
    (IntermediateField.inclusion_injective hle)

/-- **约化**：若两个 `z` 已经代数独立（生成域超越次数 ≥ 2），则二元 Schanuel 不等式成立。 -/
theorem carlitzSchanuelBinary_conclusion_of_trdeg_two {z₁ z₂ : KInf}
    (h : 2 ≤ Algebra.trdeg KAdjoin
      ↥(IntermediateField.adjoin KAdjoin ({z₁, z₂} : Set KInf))) :
    2 ≤ Algebra.trdeg KAdjoin
      ↥(IntermediateField.adjoin KAdjoin
        ({z₁, z₂, expCarlitzEval z₁, expCarlitzEval z₂} : Set KInf)) := by
  refine h.trans (trdeg_adjoin_le_adjoin_of_subset ?_)
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
  tauto

end Omega
end Positive
end FormalDerivativeSchanuel
