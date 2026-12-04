import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# 任意域扩张中的超越次数下界

把代数独立有限族生成域的超越次数估计从具体 Carlitz 求值域中分离出来。
这里不依赖 `LaurentSeries`、赋值或 Carlitz 指数，因而可直接用于 `C∞`。
-/

namespace FormalDerivativeSchanuel

open Cardinal

universe u

/-- **代数独立有限族的值域给出 trdeg 下界**：若 `z : Fin n → C` 在 `K` 上代数独立，
则 `K(z_i)` 的超越次数至少为 `n`。 -/
theorem fin_card_le_trdeg_adjoin_range
    {K C : Type u} [Field K] [Field C] [Algebra K C]
    {n : ℕ} {z : Fin n → C} (h : AlgebraicIndependent K z) :
    (n : Cardinal) ≤ Algebra.trdeg K
      ↥(IntermediateField.adjoin K (Set.range z)) := by
  have hinj : Function.Injective z := h.injective
  let A : IntermediateField K C := IntermediateField.adjoin K (Set.range z)
  let v : Fin n → A := fun i =>
    ⟨z i, IntermediateField.subset_adjoin K _ (Set.mem_range_self i)⟩
  have hv_inj : Function.Injective v := by
    intro i j hij
    exact hinj (congrArg Subtype.val hij)
  have hcomp : AlgebraicIndependent K
      ((fun j : ↥(Set.range v) => (j : C)) ∘ (Equiv.ofInjective v hv_inj)) := by
    convert h using 1
    funext i
    simp [v, Equiv.ofInjective]
  have hs' : AlgebraicIndependent K (fun j : ↥(Set.range v) => (j : C)) :=
    (algebraicIndependent_equiv (Equiv.ofInjective v hv_inj)).mp hcomp
  have hs : AlgebraicIndepOn K id (Set.range v) :=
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
  have h3 : Cardinal.mk ↥t = Algebra.trdeg K ↥A :=
    IsTranscendenceBasis.cardinalMk_eq_trdeg ht
  rw [← h3]
  exact le_trans h2 h1

/-- **生成域扩张保持 trdeg 下界**：若 `K(S)` 的 trdeg ≥ `n`，且 `S ⊆ T`，
则 `K(T)` 的 trdeg ≥ `n`。 -/
theorem le_trdeg_adjoin_of_subset
    {K C : Type u} [Field K] [Field C] [Algebra K C]
    {n : Cardinal} {S T : Set C}
    (hST : S ⊆ T)
    (h : n ≤ Algebra.trdeg K ↥(IntermediateField.adjoin K S)) :
    n ≤ Algebra.trdeg K ↥(IntermediateField.adjoin K T) := by
  have hle : IntermediateField.adjoin K S ≤ IntermediateField.adjoin K T := by
    rw [IntermediateField.adjoin_le_iff]
    exact fun x hx => IntermediateField.subset_adjoin K T (hST hx)
  exact h.trans (trdeg_le_of_injective (IntermediateField.inclusion hle)
    (IntermediateField.inclusion_injective hle))

end FormalDerivativeSchanuel
