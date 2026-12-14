import FormalDerivativeCollatz.PrefixStability
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! A set missing a nearby dyadic cell at arbitrarily fine scales
around each of its points has Lebesgue measure zero. -/

namespace FormalDerivativeCollatz

open Set MeasureTheory Filter Metric Topology
set_option autoImplicit false
set_option maxHeartbeats 1100000

noncomputable def prefixCenter (j k : ℕ) : ℝ := ((k:ℝ)+1/2) / 2^j
noncomputable def prefixRadius (j : ℕ) : ℝ := 1 / (4 * 2^j)

theorem prefix_inner_ball {x : ℝ} {j k : ℕ}
    (h : x ∈ closedBall (prefixCenter j k) (prefixRadius j)) :
    dyadicPrefix x j = k := by
  rw [mem_closedBall,Real.dist_eq,abs_le,prefixCenter,prefixRadius] at h
  have hd : 0 < (2:ℝ)^j := by positivity
  obtain ⟨hl,hu⟩ := h
  field_simp at hl hu
  unfold dyadicPrefix
  apply Nat.floor_eq_iff (by linarith : 0 ≤ (2:ℝ)^j*x) |>.mpr
  constructor <;> linarith

theorem prefix_near_ball {x : ℝ} (hx : 0 < x) {j k : ℕ}
    (hl : k ≤ dyadicPrefix x j + 4) (hu : dyadicPrefix x j ≤ k+4) :
    x ∈ closedBall (prefixCenter j k) (24 * prefixRadius j) := by
  have ha : (k:ℝ) ≤ dyadicPrefix x j + (4:ℝ) := by exact_mod_cast hl
  have hb : (dyadicPrefix x j:ℝ) ≤ k + (4:ℝ) := by exact_mod_cast hu
  unfold dyadicPrefix at ha hb
  have h₁ := Nat.floor_le (show (0:ℝ) ≤ 2^j*x by positivity)
  have h₂ := Nat.lt_floor_add_one ((2:ℝ)^j*x)
  rw [mem_closedBall,Real.dist_eq,abs_le,prefixCenter,prefixRadius]
  constructor <;> field_simp <;> linarith

theorem prefixRadius_limit : Tendsto prefixRadius atTop (𝓝[>] 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)).div_const 4
  rw [zero_div] at h
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨h.congr' (Eventually.of_forall fun j => ?_),Eventually.of_forall fun j => ?_⟩
  · simp only [prefixRadius,div_pow,one_pow]
    ring
  · change 0 < prefixRadius j
    unfold prefixRadius
    positivity

theorem null_of_missing_prefix_cells {S : Set ℝ}
    (holes : ∀ x ∈ S, 0 < x ∧ ∀ N : ℕ, ∃ j ≥ N, ∃ k : ℕ,
      k ≤ dyadicPrefix x j + 4 ∧ dyadicPrefix x j ≤ k+4 ∧
        ∀ y ∈ S, dyadicPrefix y j ≠ k) : volume S = 0 := by
  by_contra hn
  obtain ⟨x,hx,hd⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hn
    (IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div volume S 24)
  obtain ⟨hp,h⟩ := holes x hx
  choose f hf g hl hu he using h
  have ht : Tendsto f atTop atTop :=
    tendsto_atTop.2 fun n => (eventually_ge_atTop n).mono fun i hi => hi.trans (hf i)
  have hlim := hd (fun i => prefixCenter (f i) (g i)) (prefixRadius ∘ f)
    (prefixRadius_limit.comp ht) (Eventually.of_forall fun i => prefix_near_ball hp (hl i) (hu i))
  have hem (i : ℕ) : S ∩ closedBall (prefixCenter (f i) (g i)) (prefixRadius (f i)) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun y hy => he i y hy.1 (prefix_inner_ball hy.2)
  simp only [Function.comp_apply,hem,measure_empty,ENNReal.zero_div] at hlim
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hlim)

end FormalDerivativeCollatz
