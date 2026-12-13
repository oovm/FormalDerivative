import FormalDerivativeRiemann.DedekindInverseAbel

/-! A return to zero for the ordinary harmonic sums, without asserting convergence from Abel summability alone. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem inverseHarmonic_return {ε : ℝ} (he : 0 < ε) :
    ∃ᶠ d : ℕ in atTop, |∑ i ∈ range d, inverseHarmonicTerm K i| < ε := by
  let g := inverseHarmonicTerm K
  have h0 : g 0 = 0 := by simp [g,inverseHarmonicTerm]
  have hpos := abel_no_positive_tail g _ (inverseHarmonic_boundary K)
    (fun _ h => inverseHarmonic_abel K h) h0 he
  have hneg := abel_no_positive_tail (fun n => -g n) _
    (show Tendsto (fun s : ℝ => -(((s:ℂ)-1) / regularZeta K s).re) (𝓝[>] 1) (𝓝 0) by
      simpa using (inverseHarmonic_boundary K).neg)
    (fun _ h => by simpa only [mul_neg] using (inverseHarmonic_abel K h).neg)
    (by simp [h0]) he
  by_contra h
  have hf : ∀ᶠ d : ℕ in atTop, ε ≤ |∑ i ∈ range d, g i| := by
    simpa only [not_frequently,not_lt] using h
  obtain ⟨m,hm⟩ := eventually_atTop.mp
    (hf.and ((inverseHarmonic_jump K).eventually (gt_mem_nhds he)))
  obtain ⟨j,hj,hs⟩ := frequently_atTop.mp hpos m
  have hl (n : ℕ) (hn : j ≤ n) : (∑ i ∈ range n, g i) ≤ -ε := by
    induction n,hn using Nat.le_induction with
    | base =>
      rcases le_abs.mp (hm j hj).1 with h|h
      · exact False.elim (hs.not_ge h)
      · linarith
    | succ n hn ih =>
      have hstep : g n < ε := (hm n (hj.trans hn)).2
      rcases le_abs.mp (hm (n+1) (by omega)).1 with h|h
      · rw [sum_range_succ] at h
        linarith
      · linarith
  obtain ⟨k,hk,hs'⟩ := frequently_atTop.mp hneg j
  rw [sum_neg_distrib] at hs'
  linarith only [hl k hk,hs']

noncomputable def blockCoefficient (d : ℕ) : ℝ :=
  (∑ i ∈ range d, inverseHarmonicTerm K i) - ((inversePartial K d).re - (normInverse K d).re) / d

theorem blockCoefficient_return {ε : ℝ} (he : 0 < ε) :
    ∃ᶠ d : ℕ in atTop, |blockCoefficient K d| < ε := by
  have ht : Tendsto (fun d : ℕ => ((inversePartial K d).re - (normInverse K d).re) / (d:ℝ)) atTop (𝓝 0) := by
    have h := (continuous_re.tendsto _).comp (inversePartial_mean K)
    have hv : Tendsto (fun d : ℕ => (inversePartial K d).re / (d:ℝ)) atTop (𝓝 0) := by
      simpa [Function.comp_def,← ofReal_natCast] using h
    simpa only [inverseHarmonicTerm,sub_div,sub_zero] using hv.sub (inverseHarmonic_jump K)
  refine ((inverseHarmonic_return K (half_pos he)).and_eventually
    (ht.abs.eventually (gt_mem_nhds (by simpa using half_pos he : |(0:ℝ)| < ε/2)))).mono ?_
  intro d hd
  exact (abs_sub _ _).trans_lt (by simpa only [add_halves] using add_lt_add hd.1 hd.2)

end FormalDerivativeRiemann.Dedekind
