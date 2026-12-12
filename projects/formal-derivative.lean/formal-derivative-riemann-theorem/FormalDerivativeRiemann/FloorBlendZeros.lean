import FormalDerivativeRiemann.BalancedFloorBlend

/-!
# 平衡阶乘权重在每个 ζ 零点处的共同消失
-/

namespace FormalDerivativeRiemann.ClassicalZeta

open Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction
open scoped ArithmeticFunction.vonMangoldt
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {ι : Type*} [Fintype ι] {w : ι → ℂ} {b : ι → ℝ}

theorem floorBlend_mellin_absolutely (hb : ∀ i, 0 < b i ∧ b i ≤ 1)
    (w : ι → ℂ) {s : ℂ} (hs : 1 < s.re) :
    s * mellin (floorBlend w b) (-s) = (∑ i, w i * (b i : ℂ)^s) * riemannZeta s := by
  have h (i : ι) : MellinConvergent (fun t => w i • floorCount (b i*t)) (-s) :=
    ((MellinConvergent.comp_mul_left (hb i).1).mpr (floorCount_convergent hs)).const_smul _
  have he : mellin (floorBlend w b) (-s) =
      ∑ i, mellin (fun t => w i • floorCount (b i*t)) (-s) := by
    unfold mellin floorBlend
    simp only [smul_sum]
    exact integral_finsetSum _ (fun i _ => h i)
  rw [he, mul_sum, sum_mul, ← floorCount_mellin hs]
  refine sum_congr rfl fun i _ => ?_
  rw [mellin_const_smul, mellin_comp_mul_left _ _ (hb i).1, neg_neg, smul_eq_mul, smul_eq_mul]
  ring

theorem floorBlend_mellin_strip
    (hb : ∀ i, 0 < b i ∧ b i ≤ 1) (hbal : ∑ i, w i * (b i : ℂ) = 0) {s : ℂ} (hs : 0 < s.re) (hs1 : s.re < 1) :
    s * mellin (floorBlend w b) (-s) = (∑ i, w i * (b i : ℂ)^s) * riemannZeta s := by
  let U := {z : ℂ | 0 < z.re} ∩ {z : ℂ | 0 < z.im}
  let V := {z : ℂ | 0 < z.re} ∩ {z : ℂ | z.re < 1}
  have hc : IsPreconnected (U ∪ V) := by
    have h₁ : Convex ℝ {z : ℂ | 0 < z.re} := convex_halfSpace_gt reLm.isLinear 0
    have h₂ : Convex ℝ {z : ℂ | 0 < z.im} := convex_halfSpace_gt imLm.isLinear 0
    have h₃ : Convex ℝ {z : ℂ | z.re < 1} := convex_halfSpace_lt reLm.isLinear 1
    apply (h₁.inter h₂).isPreconnected.union (s.re + I) _ _ (h₁.inter h₃).isPreconnected
    · simp [hs]
    · simp [hs, hs1]
  have hL : AnalyticOnNhd ℂ (fun z : ℂ => z * mellin (floorBlend w b) (-z)) (U ∪ V) :=
    fun z hz => floorBlend_analytic hb hbal z (hz.elim And.left And.left)
  have hR : AnalyticOnNhd ℂ
      (fun z : ℂ => (∑ i, w i * (b i : ℂ)^z) * riemannZeta z) (U ∪ V) := by
    have hd : Differentiable ℂ (fun z : ℂ => ∑ i, w i * (b i : ℂ)^z) := by
      apply Differentiable.fun_sum
      intro i _
      apply Differentiable.const_mul
      intro z
      exact (differentiableAt_id.const_cpow (Or.inl (ofReal_ne_zero.mpr (hb i).1.ne')))
    intro z hz
    have hn : z ≠ 1 := by
      rintro rfl
      simp [U,V] at hz
    exact (hd.analyticAt z).mul (analyticOn_riemannZeta z hn)
  have h2 : (2 + I : ℂ) ∈ U ∪ V := Or.inl (by norm_num [U])
  refine hL.eqOn_of_preconnected_of_eventuallyEq hR hc h2 ?_ (show s ∈ U ∪ V from Or.inr ⟨hs, hs1⟩)
  filter_upwards [(show ∀ᶠ z : ℂ in 𝓝 (2+I), 1 < z.re from
    (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num))] with z hz
  exact floorBlend_mellin_absolutely hb w hz

/-- 这在零点假设下是全体核的共同恒等式，不能将其当作排除零点的独立估计。 -/
theorem floorBlend_vanishes_at_zero
    (hb : ∀ i, 0 < b i ∧ b i ≤ 1) (hbal : ∑ i, w i * (b i : ℂ) = 0) {ρ : ℂ} (hr : 0 < ρ.re)
    (hz : riemannZeta ρ = 0) : mellin (floorBlend w b) (-ρ) = 0 := by
  have h1 : ρ.re < 1 := lt_of_not_ge (fun h => riemannZeta_ne_zero_of_one_le_re h hz)
  have h := floorBlend_mellin_strip hb hbal hr h1
  rw [hz, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (by rintro rfl; simp at hr)

end FormalDerivativeRiemann.ClassicalZeta
