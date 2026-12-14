import FormalDerivativeCollatz.PrefixDilation
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-! A dense family of one-sided pullbacks is enough. Compare a moving
ball at a density point with a rescaled ball at a point of density zero. -/

namespace FormalDerivativeCollatz

open Set MeasureTheory Filter Metric Topology
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {P : ℕ → Prop} {S : Set ℝ} {u : ℝ}

theorem PullsInto.ball_ratio (hu : PullsInto S u) (y r : ℝ) :
    volume (S ∩ closedBall (u*y) (u*r)) / volume (closedBall (u*y) (u*r)) ≤
      volume (S ∩ closedBall y r) / volume (closedBall y r) := by
  have hp := hu.1
  have he : (u * ·) ⁻¹' closedBall (u*y) (u*r) = closedBall y r := by
    ext z
    simp only [mem_preimage,mem_closedBall,Real.dist_eq,← mul_sub,abs_mul,abs_of_pos hp,
      mul_le_mul_iff_right₀ hp]
  have hc : ENNReal.ofReal |u⁻¹| ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  rw [← ENNReal.mul_div_mul_left _ _ hc ENNReal.ofReal_ne_top,
    ← Real.volume_preimage_mul_left hp.ne',← Real.volume_preimage_mul_left hp.ne',
    preimage_inter,he]
  apply ENNReal.div_le_div_right
  apply measure_mono_ae
  filter_upwards [hu.2] with z hz hs
  exact ⟨hz hs.1,hs.2⟩

theorem OrbitInvariant.prefix_scales_at (hP : OrbitInvariant P) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    ∃ f : ℕ → ℝ, (∀ i, PullsInto (stableSet P) (f i)) ∧
      Tendsto f atTop (𝓝 (x/y)) ∧ ∀ i, x/y < f i := by
  have hp (i : ℕ) : 0 < prefixRadius i := by unfold prefixRadius; positivity
  choose f hf hl hu using fun i => hP.dense_prefix_scales (div_pos hx hy)
    (lt_add_of_pos_right (x/y) (hp i))
  refine ⟨f,hf,?_,hl⟩
  have ht := (tendsto_nhds_of_tendsto_nhdsWithin prefixRadius_limit).const_add (x/y)
  rw [add_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun i => (hl i).le) (fun i => (hu i).le)

theorem OrbitInvariant.stableSet_zero_one (hP : OrbitInvariant P) :
    volume (stableSet P) = 0 ∨ ∀ᵐ x : ℝ, 0 < x → PrefixStable P x := by
  classical
  by_cases hs : volume (stableSet P) = 0
  · exact Or.inl hs
  right
  obtain ⟨x,hx,hd⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hs
    (IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div volume (stableSet P) 1)
  filter_upwards [Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet
    volume (measurable_stableSet P)] with y hy hp
  by_contra hn
  have hy' : y ∉ stableSet P := fun h => hn h.2
  rw [indicator_of_notMem hy'] at hy
  obtain ⟨f,hf,ht,hl⟩ := hP.prefix_scales_at hx.1 hp
  let r (i : ℕ) := y - x / f i
  have hf₀ (i : ℕ) := (hf i).1
  have hpos (i : ℕ) : 0 < r i := by
    rw [show r i = y - x/f i by rfl,sub_pos,div_lt_iff₀ (hf₀ i),mul_comm]
    exact (div_lt_iff₀ hp).mp (hl i)
  have hr : Tendsto r atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall hpos⟩
    have hw := (tendsto_const_nhds (x := y)).sub
      ((tendsto_const_nhds (x := x)).div ht (div_pos hx.1 hp).ne')
    simpa only [r,Pi.div_apply,div_div_eq_mul_div,mul_div_cancel_left₀ _ hx.1.ne',sub_self] using hw
  have hr' : Tendsto (fun i => f i*r i) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall (fun i => mul_pos (hf₀ i) (hpos i))⟩
    simpa only [mul_zero] using ht.mul (tendsto_nhds_of_tendsto_nhdsWithin hr)
  have hmem (i : ℕ) : x ∈ closedBall (f i*y) (1*(f i*r i)) := by
    have he : f i*r i = f i*y - x := by
      unfold r
      rw [mul_sub,mul_div_cancel₀ _ (hf₀ i).ne']
    rw [mem_closedBall,Real.dist_eq,abs_sub_comm,one_mul,← he,abs_of_pos (mul_pos (hf₀ i) (hpos i))]
  have h₁ := hd (fun i => f i*y) _ hr' (Eventually.of_forall hmem)
  have h₂ := hy.comp hr
  have hcontra : (1:ℝ≥0∞) ≤ 0 := le_of_tendsto_of_tendsto h₁ h₂
    (Eventually.of_forall fun i => (hf i).ball_ratio y (r i))
  exact not_le_of_gt zero_lt_one hcontra

end FormalDerivativeCollatz
