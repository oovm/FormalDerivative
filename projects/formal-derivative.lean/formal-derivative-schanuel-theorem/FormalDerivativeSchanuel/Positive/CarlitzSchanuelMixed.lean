import FormalDerivativeSchanuel.Positive.CarlitzSchanuelBinary
import FormalDerivativeSchanuel.Positive.CarlitzPeriodTranscend

/-!
# 二元 Schanuel 的混合实例 `(π̃, π̃+1)`（25 号 · 第 3 步·二元实例，q = 2）

按研究地图「指数值任意」二元题，本块处理一个指数值混合的实例：

* `z₁ = π̃ = carlitzPeriod`（周期，`e_C(z₁) = 0`）；
* `z₂ = π̃ + 1`（`e_C(z₂) = e_C(1)`）。

交付：

1. **桥接引理**：`x` 在多项式子代数 `F₂[θ]` 上超越 ⇒ `x ∉ k = F₂(θ)`
   （把 `CarlitzPeriodTranscendental` 的目标域从 `F₂[θ]` 提升到有理函数域 `k`）；
2. 在 `ABPLifting` 下 `π̃ ∉ k`，进而 `(π̃, π̃+1)` 在 `k` 上线性无关；
3. **化归**：若 `π̃` 与 `e_C(1)` 在 `k` 上代数独立，则
   `trdeg_k k(π̃, π̃+1, e_C π̃, e_C(π̃+1)) ≥ 2`。

第 3 条把该实例的二元 Schanuel 不等式化归为经典输入 `π̃` 与 `e_C(1)` 的代数独立
（`q=2` 时属公开难题）；本块只交付化归，不声称该经典输入已证。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace Omega

open Polynomial

/-- 系数多项式子代数 `F₂[θ] ⊆ k∞`。 -/
noncomputable abbrev ThetaPolyAlg : Subalgebra (ZMod 2) KInf :=
  Algebra.adjoin (ZMod 2) ({thetaInf} : Set KInf)

/-! ## 从 `F₂[θ]`-超越到 `k`-外 -/

/-- **桥接引理**：在多项式子代数 `F₂[θ]` 上超越的元素不属于 `k = F₂(θ)`。

证明：若 `x = r/s`（`r,s ∈ F₂[θ]`），则 `s·X − r` 是非零多项式且在 `x` 处取零
（`s = 0` 时用 `X`），与超越性矛盾。 -/
theorem not_mem_KAdjoin_of_transcendental {x : KInf}
    (htrans : Transcendental ThetaPolyAlg x) : x ∉ KAdjoin := by
  intro hmem
  obtain ⟨r, hr, s, hs, hrs⟩ :=
    (IntermediateField.mem_adjoin_iff_div.mp hmem :
      ∃ r ∈ ThetaPolyAlg, ∃ s ∈ ThetaPolyAlg, x = r / s)
  rw [transcendental_iff] at htrans
  by_cases hs0 : s = 0
  · have hx0 : x = 0 := by rw [hrs, hs0]; simp
    have hpne : (Polynomial.X : Polynomial ↥ThetaPolyAlg) ≠ 0 := Polynomial.X_ne_zero
    have hpzero : Polynomial.aeval x (Polynomial.X : Polynomial ↥ThetaPolyAlg) = 0 := by
      simp [hx0]
    exact hpne (htrans _ hpzero)
  · have hcoeff1 : (Polynomial.C (⟨s, hs⟩ : ↥ThetaPolyAlg) * Polynomial.X
        : Polynomial ↥ThetaPolyAlg).coeff 1 = ⟨s, hs⟩ := by
      rw [Polynomial.coeff_C_mul_X]
      simp
    have hcoeff2 :
        (Polynomial.C (⟨r, hr⟩ : ↥ThetaPolyAlg) : Polynomial ↥ThetaPolyAlg).coeff 1 = 0 := by
      simp
    have hpne : (Polynomial.C (⟨s, hs⟩ : ↥ThetaPolyAlg) * Polynomial.X
        - Polynomial.C (⟨r, hr⟩ : ↥ThetaPolyAlg) : Polynomial ↥ThetaPolyAlg) ≠ 0 := by
      intro hp
      have hcoeff := congrArg (fun q : Polynomial ↥ThetaPolyAlg => q.coeff 1) hp
      rw [Polynomial.coeff_sub, hcoeff1, hcoeff2, sub_zero] at hcoeff
      exact hs0 (congrArg Subtype.val hcoeff)
    have hpzero : Polynomial.aeval x (Polynomial.C (⟨s, hs⟩ : ↥ThetaPolyAlg) * Polynomial.X
        - Polynomial.C (⟨r, hr⟩ : ↥ThetaPolyAlg) : Polynomial ↥ThetaPolyAlg) = 0 := by
      have h1 : Polynomial.aeval x (Polynomial.C (⟨s, hs⟩ : ↥ThetaPolyAlg)) = s := by
        simp [Subalgebra.algebraMap_apply]
      have h2 : Polynomial.aeval x (Polynomial.C (⟨r, hr⟩ : ↥ThetaPolyAlg)) = r := by
        simp [Subalgebra.algebraMap_apply]
      rw [map_sub, map_mul, h1, h2, Polynomial.aeval_X, hrs]
      field_simp
      ring
    exact hpne (htrans _ hpzero)

/-- `ABPLifting` 下 `π̃ ∉ k = F₂(θ)`。 -/
theorem carlitzPeriod_not_mem_KAdjoin (hABP : ABPLifting) :
    carlitzPeriod ∉ KAdjoin :=
  not_mem_KAdjoin_of_transcendental (carlitzPeriod_transcendental_of_abp hABP)

/-! ## `(π̃, π̃+1)` 的 `k`-线性无关 -/

/-- **`(π̃, π̃+1)` 在 `k` 上线性无关**（`ABPLifting` 下）。 -/
theorem linearIndependent_carlitzPeriod_add_one (hABP : ABPLifting) :
    LinearIndependent KAdjoin ![carlitzPeriod, carlitzPeriod + 1] := by
  have hmem : carlitzPeriod ∉ KAdjoin := carlitzPeriod_not_mem_KAdjoin hABP
  have hne : carlitzPeriod ≠ 0 := carlitzPeriod_ne_zero
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hg' : ((g 0 : KInf) + (g 1 : KInf)) * carlitzPeriod + (g 1 : KInf) = 0 := by
    rw [Fin.sum_univ_two] at hg
    simpa [IntermediateField.smul_def, smul_eq_mul, add_mul, mul_add, add_comm,
      add_left_comm, add_assoc] using hg
  have hg1 : g 1 = 0 := by
    by_contra h1
    by_cases hsum : (g 0 : KInf) + (g 1 : KInf) = 0
    · have hzero : (g 1 : KInf) = 0 := by simpa [hsum] using hg'
      exact h1 (Subtype.ext hzero)
    · have hπ : carlitzPeriod
          = (-(g 1 : KInf)) / ((g 0 : KInf) + (g 1 : KInf)) := by
        rw [eq_div_iff hsum]
        linear_combination hg'
      exact hmem (hπ ▸ div_mem (neg_mem (g 1).2) (add_mem (g 0).2 (g 1).2))
  intro i
  fin_cases i
  · have h0 : (g 0 : KInf) * carlitzPeriod = 0 := by
      simpa [hg1] using hg'
    have hzero : (g 0 : KInf) = 0 := (mul_eq_zero.mp h0).resolve_right hne
    exact Subtype.ext hzero
  · exact hg1

/-! ## 混合实例的 trdeg 化归 -/

/-- **混合实例化归**：若 `π̃` 与 `e_C(1)` 在 `k` 上代数独立，则
`trdeg_k k(π̃, π̃+1, e_C π̃, e_C(π̃+1)) ≥ 2`。 -/
theorem carlitzSchanuelBinary_period_add_one
    (hind : AlgebraicIndependent KAdjoin ![carlitzPeriod, expCarlitzEval 1]) :
    2 ≤ Algebra.trdeg KAdjoin
      ↥(IntermediateField.adjoin KAdjoin
        ({carlitzPeriod, carlitzPeriod + 1,
          expCarlitzEval carlitzPeriod, expCarlitzEval (carlitzPeriod + 1)} : Set KInf)) := by
  have hpair := two_le_trdeg_adjoin_pair hind
  refine hpair.trans (trdeg_adjoin_le_adjoin_of_subset ?_)
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · simp
  · have heq : expCarlitzEval (carlitzPeriod + 1) = expCarlitzEval 1 := by
      rw [expCarlitzEval_add, periodIdentification, zero_add]
    rw [heq]
    simp

end Omega
end Positive
end FormalDerivativeSchanuel
