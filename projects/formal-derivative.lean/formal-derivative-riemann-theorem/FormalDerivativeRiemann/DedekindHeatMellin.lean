import FormalDerivativeRiemann.DedekindPrimeHeat

/-!
# 平滑保留零点障碍：Γ 因子在右半平面没有零点
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex Filter Topology Asymptotics MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem primeHeat_mellin {s : ℂ} (hs : 1 < s.re) :
    mellin (primeHeat K) s = Gamma s * LSeries (primeDeviation K) s := by
  have ha : Summable (fun n : ℕ => ‖heatCoeff K n‖ / (n : ℝ) ^ s.re) := by
    convert! (primeDeviation_summable K hs).norm using 1
    funext n
    by_cases hn : n = 0
    · simp [hn, heatCoeff]
    · simp [heatCoeff, hn, norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
  have h := hasSum_mellin (a := heatCoeff K) (p := fun n => (n : ℝ)) (F := primeHeat K)
    (fun n => by
      by_cases hn : n = 0
      · exact Or.inl (by simp [heatCoeff, hn])
      · exact Or.inr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)))
    (zero_lt_one.trans hs) (fun _ ht => (heatTerm_summable K ht).hasSum) ha
  refine HasSum.unique h ?_
  refine ((primeDeviation_summable K hs).hasSum.mul_left (Gamma s)).congr_fun fun n => ?_
  by_cases hn : n = 0 <;> simp [heatCoeff, hn, LSeries.term, mul_div_assoc]

theorem primeHeat_mellin_analytic {a : ℝ} (ha : 0 ≤ a)
    (h : primeHeat K =O[𝓝[>] 0] fun t : ℝ => t ^ (-a)) :
    AnalyticOnNhd ℂ (fun s => mellin (primeHeat K) s / Gamma s) {s : ℂ | a < s.re} := by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const continuous_re)
  intro s hs
  change a < s.re at hs
  obtain ⟨k,hk⟩ := exists_nat_gt (max 1 s.re)
  obtain ⟨hk₁,hk₂⟩ := max_lt_iff.mp hk
  have hne : ∀ m : ℕ, s ≠ -m := by
    intro m he
    have hpos := ha.trans_lt hs
    rw [he, neg_re, natCast_re] at hpos
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hd := mellin_differentiableAt_of_isBigO_rpow (s := s)
    ((primeHeat_continuous K).locallyIntegrableOn measurableSet_Ioi)
    (primeHeat_decay K (k := k) (by exact_mod_cast hk₁)) hk₂ h hs
  exact (hd.div (differentiableAt_Gamma s hne) (Gamma_ne_zero hne)).differentiableWithinAt

theorem primeHeat_not_isBigO {ρ : ℂ} (hz : continuedZeta K ρ = 0) (hlt : ρ.re < 1)
    {a : ℝ} (ha : 0 ≤ a) (hρ : a < ρ.re) :
    ¬ (primeHeat K =O[𝓝[>] 0] fun t : ℝ => t ^ (-a)) := by
  intro h
  refine primeDeviation_no_extension K ha hρ hlt hz (primeHeat_mellin_analytic K ha h) ?_
  intro s hs
  rw [primeHeat_mellin K hs, mul_div_cancel_left₀ _ (Gamma_ne_zero_of_re_pos (zero_lt_one.trans hs))]

theorem primeHeat_exceeds {ρ : ℂ} (hz : continuedZeta K ρ = 0) (hlt : ρ.re < 1)
    {a : ℝ} (ha : 0 ≤ a) (hρ : a < ρ.re) (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ t < δ ∧ C * t ^ (-a) < ‖primeHeat K t‖ := by
  by_contra! h
  apply primeHeat_not_isBigO K hz hlt ha hρ
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hδ)] with t ht htd
  change 0 < t at ht
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ t ^ (-a))]
  exact h t ht htd

theorem primeHeat_right_half_exclusion
    (h : ∀ a : ℝ, 1/2 < a → primeHeat K =O[𝓝[>] 0] fun t : ℝ => t ^ (-a))
    {ρ : ℂ} (hr : 1/2 < ρ.re) (hne : ρ ≠ 1) : continuedZeta K ρ ≠ 0 := by
  rcases lt_or_ge ρ.re 1 with hlt | hge
  · obtain ⟨a,ha,hρ⟩ := exists_between hr
    exact fun hz => primeHeat_not_isBigO K hz hlt (by linarith) hρ (h a ha)
  exact continuedZeta_ne_zero_of_one_le K hge hne

end FormalDerivativeRiemann.Dedekind
