import FormalDerivativeSchanuel.Positive.CarlitzBinaryInstanceG

/-!
# 一般素数幂 `q = p^f`：Papanikolas 判据接口与二元 Schanuel 目标（25 号 · 「验收按所有 q」）

把 `q = 2` 的 `CarlitzBinaryAlgebraicIndependent` 与 `CarlitzSchanuelBinary`
推广到任意有限域 `F`（`q = #F = p^f`）：

* `KAdjoinG = F(θ)`、外部输入 `CarlitzLogCriterionG`（指数值属于 `k = F(θ)` 的
  Papanikolas Carlitz 对数定理特例）；
* 二元实例 `λ₁ = log_C(u)`、`λ₂ = log_C(w)` 满足判据前提，故在 `k` 上代数独立；
* 登记 `CarlitzSchanuelBinaryG`：`k`-线性无关的任意 `z₁, z₂`，
  `k(z₁,z₂,e_C z₁,e_C z₂)` 的超越次数 ≥ 2；
* 核心引理 `two_le_trdeg_adjoin_pair_G` 与代数值情形
  `carlitzSchanuelBinaryOfAlgebraicValues_G`，并取到二元实例的 `trdeg ≥ 2`；
* `trdeg_adjoin_le_adjoin_of_subset_G` 与 `carlitzSchanuelBinary_conclusion_of_trdeg_two_G`
  把「指数值任意」情形化归为 `z₁, z₂` 已代数独立。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace OmegaGen

open Cardinal

variable (F : Type*) [Field F] [Fintype F]
variable (p f : ℕ) [Fact (Nat.Prime p)] [CharP F p]

/-! ## 基域与判据 -/

/-- 基域 `k = F(θ)`，作为 `k∞` 的中间域。 -/
noncomputable abbrev KAdjoinG : IntermediateField F (LaurentSeries F) :=
  IntermediateField.adjoin F ({thetaG F} : Set (LaurentSeries F))

/-- **Papanikolas Carlitz 对数判据**（外部数学输入，`α_i ∈ k` 特例，一般 `q`）：

若 `z₁,…,z_n ∈ k∞` 的指数值 `e_C(z_i)` 全在 `k = F(θ)` 中，且 `z_i` 在 `k` 上
线性无关，则 `z_i` 在 `k` 上代数独立。 -/
def CarlitzLogCriterionG : Prop :=
  ∀ (n : ℕ) (z : Fin n → LaurentSeries F),
    (∀ i, expCarlitzEvalG F (z i) ∈ KAdjoinG F) →
    LinearIndependent (KAdjoinG F) z →
    AlgebraicIndependent (KAdjoinG F) z

/-! ## 二元实例满足判据前提 -/

/-- 二元实例的指数值属于 `k`：`e_C(λ₁) = u`、`e_C(λ₂) = w`。 -/
theorem carlitzBinary_exp_mem_adjoin_G (hf : 1 ≤ f)
    (hcard : Fintype.card F = p ^ f) (i : Fin 2) :
    expCarlitzEvalG F (![lamG₁ F, lamG₂ F] i) ∈ KAdjoinG F := by
  fin_cases i
  · simpa [expCarlitzEvalG_lamG₁ F p f hf hcard] using uG_mem_adjoin F
  · simpa [expCarlitzEvalG_lamG₂ F p f hf hcard] using wG_mem_adjoin F

/-- **二元实例在 `k` 上线性无关**（由清分母版本转写）。 -/
theorem carlitzBinary_linearIndependent_KAdjoin_G (hf : 1 ≤ f)
    (hcard : Fintype.card F = p ^ f) :
    LinearIndependent (KAdjoinG F) ![lamG₁ F, lamG₂ F] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hg' : (g 0 : LaurentSeries F) * lamG₁ F + (g 1 : LaurentSeries F) * lamG₂ F = 0 := by
    simpa [Fin.sum_univ_two, IntermediateField.smul_def, smul_eq_mul] using hg
  obtain ⟨h0, h1⟩ := carlitzBinary_linearIndependent_adjoin_G F p f hf hcard
    (g 0 : LaurentSeries F) (g 1 : LaurentSeries F) (g 0).2 (g 1).2 hg'
  intro i
  fin_cases i
  · exact Subtype.ext h0
  · exact Subtype.ext h1

/-- **二元实例在 `k` 上代数独立**（条件于 Papanikolas Carlitz 对数判据）。 -/
theorem carlitzBinary_algebraicIndependent_of_criterion_G (hf : 1 ≤ f)
    (hcard : Fintype.card F = p ^ f) (h : CarlitzLogCriterionG F) :
    AlgebraicIndependent (KAdjoinG F) ![lamG₁ F, lamG₂ F] :=
  h 2 ![lamG₁ F, lamG₂ F] (carlitzBinary_exp_mem_adjoin_G F p f hf hcard)
    (carlitzBinary_linearIndependent_KAdjoin_G F p f hf hcard)

/-! ## 二元 Schanuel 目标与代数值情形 -/

/-- **二元 Carlitz 型 Schanuel 目标（指数值任意，一般 `q`）**：

`z₁, z₂` 在 `k = F(θ)` 上线性无关 ⇒ `k(z₁, z₂, e_C z₁, e_C z₂)` 的超越次数 ≥ 2。 -/
def CarlitzSchanuelBinaryG : Prop :=
  ∀ z₁ z₂ : LaurentSeries F, LinearIndependent (KAdjoinG F) ![z₁, z₂] →
    2 ≤ Algebra.trdeg (KAdjoinG F)
      ↥(IntermediateField.adjoin (KAdjoinG F)
        ({z₁, z₂, expCarlitzEvalG F z₁, expCarlitzEvalG F z₂} : Set (LaurentSeries F)))

/-- **核心**：`k` 上代数独立的两元素生成域的超越次数 ≥ 2。 -/
theorem two_le_trdeg_adjoin_pair_G {z₁ z₂ : LaurentSeries F}
    (h : AlgebraicIndependent (KAdjoinG F) ![z₁, z₂]) :
    2 ≤ Algebra.trdeg (KAdjoinG F)
      ↥(IntermediateField.adjoin (KAdjoinG F) ({z₁, z₂} : Set (LaurentSeries F))) := by
  have hz : z₁ ≠ z₂ := by
    intro heq
    have hlin := h.linearIndependent
    rw [linearIndependent_fin2] at hlin
    exact hlin.2 1 (by simp [heq])
  let A : IntermediateField (KAdjoinG F) (LaurentSeries F) :=
    IntermediateField.adjoin (KAdjoinG F) ({z₁, z₂} : Set (LaurentSeries F))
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
  have h2 : 2 ≤ Cardinal.mk ↥(Set.range v) := by
    have hv01 : v 0 ≠ v 1 := by
      intro h01
      exact absurd (hv_inj h01) (by decide)
    have hsub : ({v 0, v 1} : Set A) ⊆ Set.range v := by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact Set.mem_range_self 0
      · exact Set.mem_range_self 1
    have hpair : Cardinal.mk ({v 0, v 1} : Set A) = 2 := by
      have hne : v 0 ∉ ({v 1} : Set A) := by simpa using hv01
      rw [Cardinal.mk_insert hne, Cardinal.mk_singleton]
      norm_num
    simpa [hpair] using Cardinal.mk_le_mk_of_subset hsub
  obtain ⟨t, hst, ht⟩ := exists_isTranscendenceBasis_superset hs
  have h1 : Cardinal.mk ↥(Set.range v) ≤ Cardinal.mk ↥t := Cardinal.mk_le_mk_of_subset hst
  have h2' : 2 ≤ Cardinal.mk ↥t := le_trans h2 h1
  have h3 : Cardinal.mk ↥t = Algebra.trdeg (KAdjoinG F) ↥A :=
    IsTranscendenceBasis.cardinalMk_eq_trdeg ht
  rwa [← h3]

/-- **代数值情形**：`e_C(z_i) ∈ k` 时 `CarlitzLogCriterionG` 给出二元 Schanuel 不等式。 -/
theorem carlitzSchanuelBinaryOfAlgebraicValues_G (h : CarlitzLogCriterionG F)
    (z₁ z₂ : LaurentSeries F) (he₁ : expCarlitzEvalG F z₁ ∈ KAdjoinG F)
    (he₂ : expCarlitzEvalG F z₂ ∈ KAdjoinG F)
    (hlin : LinearIndependent (KAdjoinG F) ![z₁, z₂]) :
    2 ≤ Algebra.trdeg (KAdjoinG F)
      ↥(IntermediateField.adjoin (KAdjoinG F)
        ({z₁, z₂, expCarlitzEvalG F z₁, expCarlitzEvalG F z₂} : Set (LaurentSeries F))) := by
  have hind : AlgebraicIndependent (KAdjoinG F) ![z₁, z₂] := by
    refine h 2 ![z₁, z₂] ?_ hlin
    intro i
    fin_cases i
    · simpa using he₁
    · simpa using he₂
  have hA₀ := two_le_trdeg_adjoin_pair_G F hind
  have hle : IntermediateField.adjoin (KAdjoinG F) ({z₁, z₂} : Set (LaurentSeries F))
      ≤ IntermediateField.adjoin (KAdjoinG F)
          ({z₁, z₂, expCarlitzEvalG F z₁, expCarlitzEvalG F z₂} :
            Set (LaurentSeries F)) := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    apply IntermediateField.subset_adjoin
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    tauto
  exact hA₀.trans (trdeg_le_of_injective (IntermediateField.inclusion hle)
    (IntermediateField.inclusion_injective hle))

/-- **二元实例的超越次数结论**（条件于 Papanikolas 判据）：

`λ₁, λ₂, e_C λ₁, e_C λ₂` 在 `k` 上生成域的超越次数 ≥ 2。 -/
theorem carlitzBinary_trdeg_two_of_criterion_G (hf : 1 ≤ f)
    (hcard : Fintype.card F = p ^ f) (h : CarlitzLogCriterionG F) :
    2 ≤ Algebra.trdeg (KAdjoinG F)
      ↥(IntermediateField.adjoin (KAdjoinG F)
        ({lamG₁ F, lamG₂ F, expCarlitzEvalG F (lamG₁ F),
          expCarlitzEvalG F (lamG₂ F)} : Set (LaurentSeries F))) := by
  refine carlitzSchanuelBinaryOfAlgebraicValues_G F h _ _
    ?_ ?_ (carlitzBinary_linearIndependent_KAdjoin_G F p f hf hcard)
  · rw [expCarlitzEvalG_lamG₁ F p f hf hcard]
    exact uG_mem_adjoin F
  · rw [expCarlitzEvalG_lamG₂ F p f hf hcard]
    exact wG_mem_adjoin F

/-! ## 约化工具 -/

/-- **生成域对扩张的单调性**：`s ⊆ t` ⇒ `trdeg k(s) ≤ trdeg k(t)`。 -/
theorem trdeg_adjoin_le_adjoin_of_subset_G {s t : Set (LaurentSeries F)} (hst : s ⊆ t) :
    Algebra.trdeg (KAdjoinG F) ↥(IntermediateField.adjoin (KAdjoinG F) s)
      ≤ Algebra.trdeg (KAdjoinG F) ↥(IntermediateField.adjoin (KAdjoinG F) t) := by
  have hle : IntermediateField.adjoin (KAdjoinG F) s
      ≤ IntermediateField.adjoin (KAdjoinG F) t := by
    rw [IntermediateField.adjoin_le_iff]
    exact fun x hx => IntermediateField.subset_adjoin _ _ (hst hx)
  exact trdeg_le_of_injective (IntermediateField.inclusion hle)
    (IntermediateField.inclusion_injective hle)

/-- **约化**：若两个 `z` 已经代数独立（生成域超越次数 ≥ 2），则二元 Schanuel 不等式成立。 -/
theorem carlitzSchanuelBinary_conclusion_of_trdeg_two_G {z₁ z₂ : LaurentSeries F}
    (h : 2 ≤ Algebra.trdeg (KAdjoinG F)
      ↥(IntermediateField.adjoin (KAdjoinG F) ({z₁, z₂} : Set (LaurentSeries F)))) :
    2 ≤ Algebra.trdeg (KAdjoinG F)
      ↥(IntermediateField.adjoin (KAdjoinG F)
        ({z₁, z₂, expCarlitzEvalG F z₁, expCarlitzEvalG F z₂} : Set (LaurentSeries F))) := by
  refine h.trans (trdeg_adjoin_le_adjoin_of_subset_G F ?_)
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
  tauto

end OmegaGen
end Positive
end FormalDerivativeSchanuel
