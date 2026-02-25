import FormalDerivativeSchanuel.Positive.CarlitzSchanuelG
import FormalDerivativeSchanuel.Positive.CarlitzSchanuelMixedG
import FormalDerivativeSchanuel.Positive.CarlitzTangency

/-!
# 一般素数幂 `q`：`n` 元加常数混合族（25 号 · 「验收按所有 q」）

把二元加常数化归 `carlitzSchanuelBinary_add_const_G` 推广到任意 `n`：

取族 `w`（`w 0 = z`，`w (i+1) = z + c_i`），其指数值为
`e_C(w_i) = e_C(z) + e_C(c_i)`，故 `e_C(c_i) = e_C(w (i+1)) − e_C(w 0)` 落在
`k(w, e_C w)` 的生成域中。若 `(z, e_C(c_·))` 在 `k` 上代数独立（`m+1` 个元素），
则 `k(w, e_C w)` 的超越次数 ≥ `m+1`。

这覆盖研究地图「全 Carlitz 点值命题」在「`z` 加常数族」这一整类混合输入上的情形。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace OmegaGen

open Cardinal

variable (F : Type*) [Field F] [Fintype F]
variable (p f : ℕ) [Fact (Nat.Prime p)] [CharP F p]

/-- **`n = m+1` 元加常数混合族的 trdeg 化归**。

`w` 是 `Fin (m+1)` 族的「`z` 加常数」版本（`w 0 = z`，`w (i+1) = z + c i`）；
若 `Fin.cons z (e_C ∘ c)` 在 `k` 上代数独立，则 `k(w, e_C w)` 的超越次数 ≥ `m+1`。 -/
theorem carlitzSchanuel_add_const_G (hcard : Fintype.card F = p ^ f)
    (m : ℕ) (z : LaurentSeries F) (c u : Fin m → LaurentSeries F)
    (w : Fin (m + 1) → LaurentSeries F)
    (hw0 : w 0 = z) (hws : ∀ i, w (Fin.succ i) = z + c i)
    (he : ∀ i, expCarlitzEvalG F (c i) = u i)
    (hind : AlgebraicIndependent (KAdjoinG F)
      (Fin.cons z u : Fin (m + 1) → LaurentSeries F)) :
    ((m + 1 : ℕ) : Cardinal) ≤ Algebra.trdeg (KAdjoinG F)
      ↥(IntermediateField.adjoin (KAdjoinG F)
        (Set.range w ∪ Set.range (fun i : Fin (m + 1) => expCarlitzEvalG F (w i)))) := by
  have hpair := card_le_trdeg_adjoin_range_G F
    (z := (Fin.cons z u : Fin (m + 1) → LaurentSeries F)) hind
  have hle : IntermediateField.adjoin (KAdjoinG F)
        (Set.range (Fin.cons z u : Fin (m + 1) → LaurentSeries F))
      ≤ IntermediateField.adjoin (KAdjoinG F)
          (Set.range w ∪ Set.range (fun i : Fin (m + 1) => expCarlitzEvalG F (w i))) := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    obtain ⟨i, rfl⟩ := hx
    refine Fin.cases ?_ ?_ i
    · rw [Fin.cons_zero, ← hw0]
      exact IntermediateField.subset_adjoin _ _ (Or.inl (Set.mem_range_self 0))
    · intro j
      have h1 : expCarlitzEvalG F (w (Fin.succ j)) ∈
          IntermediateField.adjoin (KAdjoinG F)
            (Set.range w ∪ Set.range (fun i : Fin (m + 1) => expCarlitzEvalG F (w i))) :=
        IntermediateField.subset_adjoin _ _ (Or.inr (Set.mem_range_self _))
      have h2 : expCarlitzEvalG F (w 0) ∈
          IntermediateField.adjoin (KAdjoinG F)
            (Set.range w ∪ Set.range (fun i : Fin (m + 1) => expCarlitzEvalG F (w i))) :=
        IntermediateField.subset_adjoin _ _ (Or.inr (Set.mem_range_self _))
      have heq : u j = expCarlitzEvalG F (w (Fin.succ j)) - expCarlitzEvalG F (w 0) := by
        rw [hws j, hw0, expCarlitzEvalG_add F p f hcard z (c j), ← he j]
        ring
      rw [Fin.cons_succ, heq]
      exact sub_mem h1 h2
  exact hpair.trans (trdeg_le_of_injective (IntermediateField.inclusion hle)
    (IntermediateField.inclusion_injective hle))

/-- **一般指数差族的 trdeg 化归**：族 `w : Fin (m+1) → k∞` 的「指数差族」
`(w 0, e_C(w_1 − w_0), …, e_C(w_m − w_0))` 若在 `k` 上代数独立，则
`k(w, e_C w)` 的超越次数 ≥ `m+1`。

证明：`e_C(w_i − w_0) = e_C(w_i) − e_C(w_0)`（加性与 `e_C(−z) = −e_C(z)`），
故指数差族落入 `k(w, e_C w)` 的生成域。加常数族（`w_i = z + c_i`）与周期混合
（`w = (π̃, π̃+c)`）都是它的特例。 -/
theorem carlitzSchanuel_of_exp_diff_G (hcard : Fintype.card F = p ^ f)
    (m : ℕ) (w : Fin (m + 1) → LaurentSeries F)
    (hind : AlgebraicIndependent (KAdjoinG F)
      (Fin.cons (w 0) (fun i : Fin m =>
        expCarlitzEvalG F (w (Fin.succ i) - w 0)) : Fin (m + 1) → LaurentSeries F)) :
    ((m + 1 : ℕ) : Cardinal) ≤ Algebra.trdeg (KAdjoinG F)
      ↥(IntermediateField.adjoin (KAdjoinG F)
        (Set.range w ∪ Set.range (fun i : Fin (m + 1) => expCarlitzEvalG F (w i)))) := by
  have hpair := card_le_trdeg_adjoin_range_G F
    (z := (Fin.cons (w 0) (fun i : Fin m =>
      expCarlitzEvalG F (w (Fin.succ i) - w 0)) : Fin (m + 1) → LaurentSeries F)) hind
  have hle : IntermediateField.adjoin (KAdjoinG F)
        (Set.range (Fin.cons (w 0) (fun i : Fin m =>
          expCarlitzEvalG F (w (Fin.succ i) - w 0)) : Fin (m + 1) → LaurentSeries F))
      ≤ IntermediateField.adjoin (KAdjoinG F)
          (Set.range w ∪ Set.range (fun i : Fin (m + 1) => expCarlitzEvalG F (w i))) := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    obtain ⟨i, rfl⟩ := hx
    refine Fin.cases ?_ ?_ i
    · rw [Fin.cons_zero]
      exact IntermediateField.subset_adjoin _ _ (Or.inl (Set.mem_range_self 0))
    · intro j
      rw [Fin.cons_succ]
      have h1 : expCarlitzEvalG F (w (Fin.succ j)) ∈
          IntermediateField.adjoin (KAdjoinG F)
            (Set.range w ∪ Set.range (fun i : Fin (m + 1) => expCarlitzEvalG F (w i))) :=
        IntermediateField.subset_adjoin _ _ (Or.inr (Set.mem_range_self _))
      have h2 : expCarlitzEvalG F (w 0) ∈
          IntermediateField.adjoin (KAdjoinG F)
            (Set.range w ∪ Set.range (fun i : Fin (m + 1) => expCarlitzEvalG F (w i))) :=
        IntermediateField.subset_adjoin _ _ (Or.inr (Set.mem_range_self _))
      have hneg : expCarlitzEvalG F (-(w 0)) = -expCarlitzEvalG F (w 0) :=
        expCarlitzEvalG_neg F p f hcard (w 0)
      have heq : expCarlitzEvalG F (w (Fin.succ j) - w 0)
          = expCarlitzEvalG F (w (Fin.succ j)) - expCarlitzEvalG F (w 0) := by
        rw [sub_eq_add_neg, expCarlitzEvalG_add F p f hcard, hneg, sub_eq_add_neg]
      rw [heq]
      exact sub_mem h1 h2
  exact hpair.trans (trdeg_le_of_injective (IntermediateField.inclusion hle)
    (IntermediateField.inclusion_injective hle))

/-- **二元「指数差」化归**：对任意 `z, y`，若 `z` 与 `e_C(y − z)` 在 `k` 上代数独立，
则 `k(z, y, e_C z, e_C y)` 的超越次数 ≥ 2。

这是二元加常数族 `carlitzSchanuelBinary_add_const_G` 的严格推广（`c = y − z` 不受限制），
证明只用 `e_C(y − z) = e_C(y) − e_C(z)`。 -/
theorem carlitzSchanuelBinary_of_exp_diff_G (hcard : Fintype.card F = p ^ f)
    (z y : LaurentSeries F)
    (hind : AlgebraicIndependent (KAdjoinG F) ![z, expCarlitzEvalG F (y - z)]) :
    2 ≤ Algebra.trdeg (KAdjoinG F)
      ↥(IntermediateField.adjoin (KAdjoinG F)
        ({z, y, expCarlitzEvalG F z, expCarlitzEvalG F y} : Set (LaurentSeries F))) := by
  have hpair := two_le_trdeg_adjoin_pair_G F hind
  have hle : IntermediateField.adjoin (KAdjoinG F)
        ({z, expCarlitzEvalG F (y - z)} : Set (LaurentSeries F))
      ≤ IntermediateField.adjoin (KAdjoinG F)
        ({z, y, expCarlitzEvalG F z, expCarlitzEvalG F y} :
          Set (LaurentSeries F)) := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact IntermediateField.subset_adjoin _ _ (by simp)
    · have h1 : expCarlitzEvalG F y ∈
          IntermediateField.adjoin (KAdjoinG F)
            ({z, y, expCarlitzEvalG F z, expCarlitzEvalG F y} :
              Set (LaurentSeries F)) :=
        IntermediateField.subset_adjoin _ _
          (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
      have h2 : expCarlitzEvalG F z ∈
          IntermediateField.adjoin (KAdjoinG F)
            ({z, y, expCarlitzEvalG F z, expCarlitzEvalG F y} :
              Set (LaurentSeries F)) :=
        IntermediateField.subset_adjoin _ _
          (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
      have heq : expCarlitzEvalG F (y - z)
          = expCarlitzEvalG F y - expCarlitzEvalG F z := by
        rw [sub_eq_add_neg, expCarlitzEvalG_add F p f hcard,
          expCarlitzEvalG_neg F p f hcard (z), sub_eq_add_neg]
      rw [heq]
      exact sub_mem h1 h2
  exact hpair.trans (trdeg_le_of_injective (IntermediateField.inclusion hle)
    (IntermediateField.inclusion_injective hle))

end OmegaGen
end Positive
end FormalDerivativeSchanuel
