import FormalDerivativeSchanuel.Positive.CarlitzSchanuelBinaryG
import FormalDerivativeSchanuel.Positive.CarlitzPeriodTranscendGen

/-!
# 一般素数幂 `q = p^f`：二元 Schanuel 的混合实例 `(π̃, π̃+1)`（25 号 · 「验收按所有 q」）

把 `q = 2` 的 `CarlitzSchanuelMixed` 推广到任意有限域 `F`（`q = #F = p^f`）：

* 桥接引理：`x` 在多项式子代数 `F[θ]` 上超越 ⇒ `x ∉ k = F(θ)`；
* `ABPLiftingG` 下 `π̃ = carlitzPeriodG ∉ k`，进而 `(π̃, π̃+1)` 在 `k` 上线性无关；
* **化归**：若 `π̃` 与 `e_C(1)` 在 `k` 上代数独立，则
  `trdeg_k k(π̃, π̃+1, e_C π̃, e_C(π̃+1)) ≥ 2`。

与 `q = 2` 不同，一般 `q` 的 `carlitzPeriodG = Ω(θ)⁻¹` 是未归一化周期，`e_C(π̃) = 0`
未知；这里改用加性差：`e_C(1) = e_C(π̃+1) − e_C(π̃)`，故无需周期识别即可把
`k(π̃, e_C 1)` 嵌入四元素生成域。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace OmegaGen

open Polynomial

variable (F : Type*) [Field F] [Fintype F]
variable (p f : ℕ) [Fact (Nat.Prime p)] [CharP F p]

/-- 系数多项式子代数 `F[θ] ⊆ k∞`。 -/
noncomputable abbrev ThetaPolyAlgG : Subalgebra F (LaurentSeries F) :=
  Algebra.adjoin F ({thetaG F} : Set (LaurentSeries F))

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- **超越性从多项式子代数提升到分式域**：`x` 在 `F[θ]` 上超越 ⇒ `x` 在 `k = F(θ)` 上超越。

用 Mathlib 的 `Algebra.IsAlgebraic.transcendental_iff`：`k` 在 `F[θ]` 上代数。 -/
theorem transcendental_KAdjoin_of_polyAlg {x : LaurentSeries F}
    (htrans : Transcendental (ThetaPolyAlgG F) x) :
    Transcendental (KAdjoinG F) x :=
  (Algebra.IsAlgebraic.transcendental_iff (ThetaPolyAlgG F) (KAdjoinG F)).mp htrans

/-! ## 从 `F[θ]`-超越到 `k`-外 -/

/-- **桥接引理**：在多项式子代数 `F[θ]` 上超越的元素不属于 `k = F(θ)`。

证明：若 `x = r/s`（`r,s ∈ F[θ]`），则 `s·X − r` 是非零多项式且在 `x` 处取零
（`s = 0` 时用 `X`），与超越性矛盾。 -/
theorem not_mem_KAdjoin_of_transcendental_G {x : LaurentSeries F}
    (htrans : Transcendental (ThetaPolyAlgG F) x) : x ∉ KAdjoinG F := by
  intro hmem
  obtain ⟨r, hr, s, hs, hrs⟩ :=
    (IntermediateField.mem_adjoin_iff_div.mp hmem :
      ∃ r ∈ ThetaPolyAlgG F, ∃ s ∈ ThetaPolyAlgG F, x = r / s)
  rw [transcendental_iff] at htrans
  by_cases hs0 : s = 0
  · have hx0 : x = 0 := by rw [hrs, hs0]; simp
    have hpne : (Polynomial.X : Polynomial ↥(ThetaPolyAlgG F)) ≠ 0 := Polynomial.X_ne_zero
    have hpzero : Polynomial.aeval x
        (Polynomial.X : Polynomial ↥(ThetaPolyAlgG F)) = 0 := by
      simp [hx0]
    exact hpne (htrans _ hpzero)
  · have hcoeff1 : (Polynomial.C (⟨s, hs⟩ : ↥(ThetaPolyAlgG F)) * Polynomial.X
        : Polynomial ↥(ThetaPolyAlgG F)).coeff 1 = ⟨s, hs⟩ := by
      rw [Polynomial.coeff_C_mul_X]
      simp
    have hcoeff2 :
        (Polynomial.C (⟨r, hr⟩ : ↥(ThetaPolyAlgG F)) :
          Polynomial ↥(ThetaPolyAlgG F)).coeff 1 = 0 := by
      simp
    have hpne : (Polynomial.C (⟨s, hs⟩ : ↥(ThetaPolyAlgG F)) * Polynomial.X
        - Polynomial.C (⟨r, hr⟩ : ↥(ThetaPolyAlgG F)) :
          Polynomial ↥(ThetaPolyAlgG F)) ≠ 0 := by
      intro hp
      have hcoeff := congrArg (fun q : Polynomial ↥(ThetaPolyAlgG F) => q.coeff 1) hp
      rw [Polynomial.coeff_sub, hcoeff1, hcoeff2, sub_zero] at hcoeff
      exact hs0 (congrArg Subtype.val hcoeff)
    have hpzero : Polynomial.aeval x
        (Polynomial.C (⟨s, hs⟩ : ↥(ThetaPolyAlgG F)) * Polynomial.X
          - Polynomial.C (⟨r, hr⟩ : ↥(ThetaPolyAlgG F)) :
            Polynomial ↥(ThetaPolyAlgG F)) = 0 := by
      have h1 : Polynomial.aeval x
          (Polynomial.C (⟨s, hs⟩ : ↥(ThetaPolyAlgG F))) = s := by
        simp [Subalgebra.algebraMap_apply]
      have h2 : Polynomial.aeval x
          (Polynomial.C (⟨r, hr⟩ : ↥(ThetaPolyAlgG F))) = r := by
        simp [Subalgebra.algebraMap_apply]
      rw [map_sub, map_mul, h1, h2, Polynomial.aeval_X, hrs]
      field_simp
      ring
    exact hpne (htrans _ hpzero)

/-- **`ABPLiftingG` 下 `π̃` 在 `k = F(θ)` 上超越**：由 `F[θ]` 上的超越性经分式域提升。 -/
theorem carlitzPeriodG_transcendental_KAdjoin (hABP : ABPLiftingG F) :
    Transcendental (KAdjoinG F) (carlitzPeriodG F) :=
  transcendental_KAdjoin_of_polyAlg F (carlitzPeriodG_transcendental_of_abpG F hABP)

/-- `ABPLiftingG` 下 `π̃ = carlitzPeriodG ∉ k = F(θ)`。 -/
theorem carlitzPeriodG_not_mem_KAdjoinG (hABP : ABPLiftingG F) :
    carlitzPeriodG F ∉ KAdjoinG F :=
  not_mem_KAdjoin_of_transcendental_G F
    (carlitzPeriodG_transcendental_of_abpG F hABP)

/-! ## `(π̃, π̃+1)` 的 `k`-线性无关 -/

/-- **`(π̃, π̃+1)` 在 `k` 上线性无关**（`ABPLiftingG` 下）。 -/
theorem linearIndependent_carlitzPeriodG_add_one_G (hABP : ABPLiftingG F) :
    LinearIndependent (KAdjoinG F) ![carlitzPeriodG F, carlitzPeriodG F + 1] := by
  have hmem : carlitzPeriodG F ∉ KAdjoinG F := carlitzPeriodG_not_mem_KAdjoinG F hABP
  have hne : carlitzPeriodG F ≠ 0 := carlitzPeriodG_ne_zero F
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hg' : ((g 0 : LaurentSeries F) + (g 1 : LaurentSeries F)) * carlitzPeriodG F
      + (g 1 : LaurentSeries F) = 0 := by
    rw [Fin.sum_univ_two] at hg
    simpa [IntermediateField.smul_def, smul_eq_mul, add_mul, mul_add, add_comm,
      add_left_comm, add_assoc] using hg
  have hg1 : g 1 = 0 := by
    by_contra h1
    by_cases hsum : (g 0 : LaurentSeries F) + (g 1 : LaurentSeries F) = 0
    · have hzero : (g 1 : LaurentSeries F) = 0 := by simpa [hsum] using hg'
      exact h1 (Subtype.ext hzero)
    · have hπ : carlitzPeriodG F
          = (-(g 1 : LaurentSeries F)) / ((g 0 : LaurentSeries F) + (g 1 : LaurentSeries F)) := by
        rw [eq_div_iff hsum]
        linear_combination hg'
      exact hmem (hπ ▸ div_mem (neg_mem (g 1).2) (add_mem (g 0).2 (g 1).2))
  intro i
  fin_cases i
  · have h0 : (g 0 : LaurentSeries F) * carlitzPeriodG F = 0 := by
      simpa [hg1] using hg'
    have hzero : (g 0 : LaurentSeries F) = 0 := (mul_eq_zero.mp h0).resolve_right hne
    exact Subtype.ext hzero
  · exact hg1

/-! ## 混合实例的 trdeg 化归 -/

/-- **混合实例化归**：若 `π̃` 与 `e_C(1)` 在 `k` 上代数独立，则
`trdeg_k k(π̃, π̃+1, e_C π̃, e_C(π̃+1)) ≥ 2`。

关键：`e_C(1) = e_C(π̃+1) − e_C(π̃)`（`e_C` 加性），故 `k(π̃, e_C 1)` 落入四元素生成域。 -/
theorem carlitzSchanuelBinary_periodG_add_one_G
    (hcard : Fintype.card F = p ^ f)
    (hind : AlgebraicIndependent (KAdjoinG F) ![carlitzPeriodG F, expCarlitzEvalG F 1]) :
    2 ≤ Algebra.trdeg (KAdjoinG F)
      ↥(IntermediateField.adjoin (KAdjoinG F)
        ({carlitzPeriodG F, carlitzPeriodG F + 1,
          expCarlitzEvalG F (carlitzPeriodG F),
          expCarlitzEvalG F (carlitzPeriodG F + 1)} : Set (LaurentSeries F))) := by
  have hpair := two_le_trdeg_adjoin_pair_G F hind
  have hle : IntermediateField.adjoin (KAdjoinG F)
        ({carlitzPeriodG F, expCarlitzEvalG F 1} : Set (LaurentSeries F))
      ≤ IntermediateField.adjoin (KAdjoinG F)
        ({carlitzPeriodG F, carlitzPeriodG F + 1,
          expCarlitzEvalG F (carlitzPeriodG F),
          expCarlitzEvalG F (carlitzPeriodG F + 1)} : Set (LaurentSeries F)) := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact IntermediateField.subset_adjoin _ _ (by simp)
    · have heq : expCarlitzEvalG F (carlitzPeriodG F + 1)
          = expCarlitzEvalG F (carlitzPeriodG F) + expCarlitzEvalG F 1 :=
        expCarlitzEvalG_add F p f hcard _ _
      have h1 : expCarlitzEvalG F (carlitzPeriodG F + 1) ∈
          IntermediateField.adjoin (KAdjoinG F)
            ({carlitzPeriodG F, carlitzPeriodG F + 1,
              expCarlitzEvalG F (carlitzPeriodG F),
              expCarlitzEvalG F (carlitzPeriodG F + 1)} : Set (LaurentSeries F)) :=
        IntermediateField.subset_adjoin _ _
          (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
      have h2 : expCarlitzEvalG F (carlitzPeriodG F) ∈
          IntermediateField.adjoin (KAdjoinG F)
            ({carlitzPeriodG F, carlitzPeriodG F + 1,
              expCarlitzEvalG F (carlitzPeriodG F),
              expCarlitzEvalG F (carlitzPeriodG F + 1)} : Set (LaurentSeries F)) :=
        IntermediateField.subset_adjoin _ _
          (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
      have hdiff : expCarlitzEvalG F 1
          = expCarlitzEvalG F (carlitzPeriodG F + 1)
            - expCarlitzEvalG F (carlitzPeriodG F) := by
        rw [heq]
        ring
      rw [hdiff]
      exact sub_mem h1 h2
  exact hpair.trans (trdeg_le_of_injective (IntermediateField.inclusion hle)
    (IntermediateField.inclusion_injective hle))

/-- **加常数混合族的一般化归**：对任意 `z, c`，若 `z` 与 `e_C(c)` 在 `k` 上代数独立，
则 `(z, z+c)` 的四元素生成域 trdeg ≥ 2。

关键：`e_C(c) = e_C(z+c) − e_C(z)`（`e_C` 加性），故 `k(z, e_C c)` 落入四元素生成域；
对 `z = π̃`、`c = 1` 即上一条混合实例。 -/
theorem carlitzSchanuelBinary_add_const_G (hcard : Fintype.card F = p ^ f)
    (z c : LaurentSeries F)
    (hind : AlgebraicIndependent (KAdjoinG F) ![z, expCarlitzEvalG F c]) :
    2 ≤ Algebra.trdeg (KAdjoinG F)
      ↥(IntermediateField.adjoin (KAdjoinG F)
        ({z, z + c, expCarlitzEvalG F z, expCarlitzEvalG F (z + c)} :
          Set (LaurentSeries F))) := by
  have hpair := two_le_trdeg_adjoin_pair_G F hind
  have hle : IntermediateField.adjoin (KAdjoinG F)
        ({z, expCarlitzEvalG F c} : Set (LaurentSeries F))
      ≤ IntermediateField.adjoin (KAdjoinG F)
        ({z, z + c, expCarlitzEvalG F z, expCarlitzEvalG F (z + c)} :
          Set (LaurentSeries F)) := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact IntermediateField.subset_adjoin _ _ (by simp)
    · have heq : expCarlitzEvalG F (z + c)
          = expCarlitzEvalG F z + expCarlitzEvalG F c :=
        expCarlitzEvalG_add F p f hcard z c
      have h1 : expCarlitzEvalG F (z + c) ∈
          IntermediateField.adjoin (KAdjoinG F)
            ({z, z + c, expCarlitzEvalG F z, expCarlitzEvalG F (z + c)} :
              Set (LaurentSeries F)) :=
        IntermediateField.subset_adjoin _ _
          (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
      have h2 : expCarlitzEvalG F z ∈
          IntermediateField.adjoin (KAdjoinG F)
            ({z, z + c, expCarlitzEvalG F z, expCarlitzEvalG F (z + c)} :
              Set (LaurentSeries F)) :=
        IntermediateField.subset_adjoin _ _
          (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
      have hdiff : expCarlitzEvalG F c
          = expCarlitzEvalG F (z + c) - expCarlitzEvalG F z := by
        rw [heq]
        ring
      rw [hdiff]
      exact sub_mem h1 h2
  exact hpair.trans (trdeg_le_of_injective (IntermediateField.inclusion hle)
    (IntermediateField.inclusion_injective hle))

/-- **对数侧混合实例 `(λ₁, λ₁+1)`**：若 `λ₁` 与 `e_C 1` 在 `k` 上代数独立，
则四元素生成域 trdeg ≥ 2。 -/
theorem carlitzSchanuelBinary_lamG₁_add_one_G (hcard : Fintype.card F = p ^ f)
    (hind : AlgebraicIndependent (KAdjoinG F) ![lamG₁ F, expCarlitzEvalG F 1]) :
    2 ≤ Algebra.trdeg (KAdjoinG F)
      ↥(IntermediateField.adjoin (KAdjoinG F)
        ({lamG₁ F, lamG₁ F + 1, expCarlitzEvalG F (lamG₁ F),
          expCarlitzEvalG F (lamG₁ F + 1)} : Set (LaurentSeries F))) :=
  carlitzSchanuelBinary_add_const_G F p f hcard (lamG₁ F) 1 hind

/-- **对数侧混合实例 `(λ₂, λ₂+1)`**：若 `λ₂` 与 `e_C 1` 在 `k` 上代数独立，
则四元素生成域 trdeg ≥ 2。 -/
theorem carlitzSchanuelBinary_lamG₂_add_one_G (hcard : Fintype.card F = p ^ f)
    (hind : AlgebraicIndependent (KAdjoinG F) ![lamG₂ F, expCarlitzEvalG F 1]) :
    2 ≤ Algebra.trdeg (KAdjoinG F)
      ↥(IntermediateField.adjoin (KAdjoinG F)
        ({lamG₂ F, lamG₂ F + 1, expCarlitzEvalG F (lamG₂ F),
          expCarlitzEvalG F (lamG₂ F + 1)} : Set (LaurentSeries F))) :=
  carlitzSchanuelBinary_add_const_G F p f hcard (lamG₂ F) 1 hind

end OmegaGen
end Positive
end FormalDerivativeSchanuel
