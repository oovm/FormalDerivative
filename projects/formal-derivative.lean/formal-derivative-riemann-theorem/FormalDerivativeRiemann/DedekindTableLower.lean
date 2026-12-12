import FormalDerivativeRiemann.DedekindTangentDisk

/-!
# 高度一给出的无条件下界：同一个常数适用于所有整基、所有 c > 4
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex Filter Topology Asymptotics MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem primeWindow_lower_of_moment_bound {c a S B : ℝ} (hc : 4 < c)
    (ha : 1/2 < a) (hac : a < c) (hs : c-a < S)
    (h : ∀ n, momentDeficit K c S n ≤ B) :
    ∀ᶠ n : ℕ in atTop, (n.factorial:ℝ)/(c-1)^(n+1) - n.factorial/(c-a)^(n+1) ≤
      primeWindowMoment K c n := by
  have hr := sub_pos.mpr hac
  have hp := hr.trans hs
  have hd := div_pos hr hp
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hd.le ((div_lt_one hp).mpr hs)
  have hlim : Tendsto (fun n : ℕ => ((c-a)/S)^(n+1)*B) atTop (𝓝 0) := by
    simpa only [pow_succ,zero_mul] using (ht.mul_const ((c-a)/S)).mul_const B
  have hw := windowDeficit_gap_tendsto K hc hr (by linarith)
  have hq := primeWindowMoment_gap_tendsto K ha hac
  have hu := (hlim.add hw).add hq
  filter_upwards [hu.eventually (gt_mem_nhds (by norm_num : (0:ℝ)+0+0 < 1))] with n hn
  have hl := mul_le_mul_of_nonneg_left (h n) (pow_nonneg hd.le (n+1))
  rw [← momentDeficit_rescale K hr hp c n] at hl
  have hden : 0 < (n.factorial:ℝ)/(c-a)^(n+1) := by positivity
  have hv : windowDeficit K c (c-a) n +
      (windowMoment K c n - primeWindowMoment K c n) / (n.factorial / (c-a)^(n+1)) < 1 := by
    linarith only [hl,hn]
  rw [windowDeficit, ← add_div, div_lt_iff₀ hden, one_mul] at hv
  linarith

theorem tableMoment_tangent_lower :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1/4 ∧ ∀ c : ℝ, 4 < c →
      ∀ᶠ n : ℕ in atTop, ∀ {ι : Type*} [Fintype ι] (b : Module.Basis ι ℤ (𝓞 K)),
        (n.factorial:ℝ)/(c-1)^(n+1) - n.factorial/(c-1+κ/c)^(n+1) ≤ tableMoment b c n := by
  obtain ⟨δ,hd,hδ,h⟩ := momentDeficit_tangent_bound K
  refine ⟨δ/2,by positivity,by linarith,fun c hc => ?_⟩
  obtain ⟨B,hB⟩ := h c (by linarith)
  have hc₁ : 1 < c := by linarith
  have hu := div_lt_self hd hc₁
  have hl := div_pos hd (zero_lt_one.trans hc₁)
  let a := 1 - δ/2/c
  have he : c-a = c-1+δ/2/c := by unfold a; ring
  have he' : δ/2/c = δ/c/2 := by ring
  have ha : 1/2 < a := by unfold a; linarith
  have hac : a < c := by unfold a; linarith
  have hs : c-a < c-1+δ/c := by rw [he]; linarith
  filter_upwards [primeWindow_lower_of_moment_bound K hc ha hac hs hB] with n hn
  intro ι inst b
  rw [he,primeWindowMoment_eq_table b] at hn
  exact hn

end FormalDerivativeRiemann.Dedekind
