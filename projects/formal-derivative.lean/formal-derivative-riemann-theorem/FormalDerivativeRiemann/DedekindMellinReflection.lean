import FormalDerivativeRiemann.DedekindCompletion
import FormalDerivativeRiemann.DedekindLogPole
import Mathlib.NumberTheory.LSeries.AbstractFuncEq

/-!
# 用实轴上的 Mellin 样本认同理想锥延拓

核的权重 k 决定参数 k*s。只要求在 2 右侧任意近处的实数样本上
认同理想级数，不假设临界带取值或 ζ 的函数方程。
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 800000

variable (K : Type*) [Field K] [NumberField K]

def matchesIdealSeries (P : WeakFEPair ℂ) (C : ℂ) : Prop :=
  ∃ᶠ x : ℝ in 𝓝[>] 2, mellin (fun t => P.f t - P.f₀) (P.k * (x : ℂ)) =
    C * (completionFactor K x * dedekindZeta K x)

variable {K} {P : WeakFEPair ℂ} {C : ℂ}

theorem matchesIdealSeries.continue_strip (h : matchesIdealSeries K P C)
    {s : ℂ} (hs : 0 < s.re) (ht : s.re < 1) :
    P.Λ (P.k * s) = C * completedZeta K s := by
  let U := readoutRegion 0 ∪ {z : ℂ | 1 < z.re}
  have hc : IsPreconnected U := by
    have hr : Convex ℝ {z : ℂ | 1 < z.re} := convex_halfSpace_gt reLm.isLinear 1
    apply (readoutRegion_preconnected hs ht).union (2 + I) _ _ hr.isPreconnected
    · exact Or.inl (by norm_num)
    · norm_num
  have ho : IsOpen {z : ℂ | 0 < z.re ∧ z ≠ 1} := by
    have h₁ : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
    have h₂ : IsOpen {z : ℂ | z ≠ 1} := isOpen_compl_singleton
    exact h₁.inter h₂
  have hu : U ⊆ {z : ℂ | 0 < z.re ∧ z ≠ 1} := by
    rintro z (hz | hz)
    · exact readoutRegion_spec hz
    · change 1 < z.re at hz
      exact ⟨zero_lt_one.trans hz, fun he => hz.ne (by rw [he, one_re])⟩
  have hl : AnalyticOnNhd ℂ (fun z : ℂ => P.Λ (P.k * z)) U := by
    refine AnalyticOnNhd.mono (DifferentiableOn.analyticOnNhd ?_ ho) hu
    intro z hz
    have hk := ofReal_ne_zero.mpr P.hk.ne'
    have hn : z ≠ 0 := fun he => hz.1.ne (by rw [he, zero_re])
    have hn' : (P.k : ℂ) * z ≠ P.k := fun he =>
      hz.2 (mul_left_cancel₀ hk (he.trans (mul_one _).symm))
    exact ((P.differentiableAt_Λ (.inl (mul_ne_zero hk hn)) (.inl hn')).comp z
      (differentiableAt_id.const_mul (P.k : ℂ))).differentiableWithinAt
  have hr : AnalyticOnNhd ℂ (fun z => C * completedZeta K z) U := by
    refine AnalyticOnNhd.mono (DifferentiableOn.analyticOnNhd ?_ ho) hu
    exact fun z hz =>
      ((completedZeta_differentiable K hz.1 hz.2).const_mul C).differentiableWithinAt
  have h2 : (2 : ℂ) ∈ U := Or.inr (by norm_num)
  refine hl.eqOn_of_preconnected_of_frequently_eq hr hc h2 ?_ (Or.inl (Or.inr ⟨hs,ht⟩))
  have hlim : Tendsto ofReal (𝓝[>] (2 : ℝ)) (𝓝[≠] (2 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within ofReal ?_ ?_
    · simpa using (continuous_ofReal.tendsto (2 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 2))
    filter_upwards [self_mem_nhdsWithin] with x hx
    change (x : ℂ) ≠ 2
    exact_mod_cast (show 2 < x from hx).ne'
  intro bad
  apply h
  filter_upwards [hlim.eventually bad, self_mem_nhdsWithin] with x hx hx'
  have h1 : 1 < x := lt_trans (by norm_num : (1 : ℝ) < 2) hx'
  have hk : P.k < ((P.k : ℂ) * (x : ℂ)).re := by
    rw [← ofReal_mul, ofReal_re]
    exact lt_mul_of_one_lt_right P.hk h1
  intro hm
  apply hx
  rw [← (P.hasMellin hk).2, hm, completedZeta, continuedZeta_eq_series K
    (show 1 < (x : ℂ).re from h1)]

/-- Self-duality belongs to the kernel. Cancellation needs a nonzero normalization. -/
theorem matchesIdealSeries.reflect (h : matchesIdealSeries K P C)
    (hC : C ≠ 0) (hd : P.symm = P) (he : P.ε = 1)
    {s : ℂ} (hs : 0 < s.re) (ht : s.re < 1) :
    completedZeta K (1 - s) = completedZeta K s := by
  have h₁ : 0 < (1 - s).re := by rw [sub_re, one_re]; linarith
  have h₂ : (1 - s).re < 1 := by rw [sub_re, one_re]; linarith
  apply mul_left_cancel₀ hC
  rw [← h.continue_strip h₁ h₂, ← h.continue_strip hs ht, mul_sub, mul_one,
    P.functional_equation, hd, he, one_smul]

theorem matchesIdealSeries.zero_iff (h : matchesIdealSeries K P C)
    (hC : C ≠ 0) (hd : P.symm = P) (he : P.ε = 1)
    {s : ℂ} (hs : 0 < s.re) (ht : s.re < 1) :
    continuedZeta K (1 - s) = 0 ↔ continuedZeta K s = 0 := by
  have h₁ : 0 < (1 - s).re := by rw [sub_re, one_re]; linarith
  have h₂ : 1 - s ≠ 1 := by
    intro e
    have hr := congrArg re e
    rw [sub_re, one_re] at hr
    linarith
  rw [← completedZeta_zero_iff K h₁ h₂, h.reflect hC hd he hs ht,
    completedZeta_zero_iff K hs (fun e => ht.ne (by rw [e, one_re]))]

end FormalDerivativeRiemann.Dedekind
