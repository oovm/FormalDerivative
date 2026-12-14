import FormalDerivativeCollatz.PrefixTrichotomy
import FormalDerivativeCollatz.BoundaryDensity
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A level average is exactly an integral of the prefix indicator.
The limiting bit therefore determines the ordinary density. -/

namespace FormalDerivativeCollatz

open Set MeasureTheory Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable def prefixCell (j k : ℕ) : Set ℝ :=
  Ico ((k:ℝ) / 2^j) (((k:ℝ)+1) / 2^j)

theorem prefixCell_iff {j k : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    x ∈ prefixCell j k ↔ dyadicPrefix x j = k := by
  rw [prefixCell,mem_Ico,dyadicPrefix,Nat.floor_eq_iff (by positivity),
    div_le_iff₀ (by positivity),lt_div_iff₀ (by positivity),mul_comm x]

theorem prefixCell_subset {j k : ℕ} (hk : k < 2^j) : prefixCell j k ⊆ Ico (0:ℝ) 1 := by
  intro x hx
  have hh : (k:ℝ)+1 ≤ 2^j := by exact_mod_cast hk
  exact ⟨(show 0 ≤ (k:ℝ)/2^j by positivity).trans hx.1,
    hx.2.trans_le ((div_le_one (by positivity)).mpr hh)⟩

noncomputable def prefixTest (P : ℕ → Prop) (c : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  (Ico (0:ℝ) 1).indicator (fun y => |orbitBit P (dyadicPrefix y j)-c|) x

theorem prefixTest_sum (P : ℕ → Prop) (c : ℝ) (j : ℕ) (x : ℝ) :
    prefixTest P c j x =
      ∑ k ∈ Finset.range (2^j), (prefixCell j k).indicator (fun _ => |orbitBit P k-c|) x := by
  unfold prefixTest
  by_cases hx : x ∈ Ico (0:ℝ) 1
  · have hmem : dyadicPrefix x j ∈ Finset.range (2^j) := by
      rw [Finset.mem_range,dyadicPrefix,Nat.floor_lt (mul_nonneg (by positivity) hx.1)]
      push_cast
      exact mul_lt_of_lt_one_right (by positivity) hx.2
    rw [indicator_of_mem hx,Finset.sum_eq_single_of_mem _ hmem,
      indicator_of_mem ((prefixCell_iff hx.1).mpr rfl)]
    intro k _ hk
    exact indicator_of_notMem (fun h => hk ((prefixCell_iff hx.1).mp h).symm) _
  · rw [indicator_of_notMem hx]
    symm
    exact Finset.sum_eq_zero fun k hk => indicator_of_notMem
      (fun h => hx (prefixCell_subset (Finset.mem_range.mp hk) h)) _

theorem prefixTest_integral (P : ℕ → Prop) (c : ℝ) (j : ℕ) :
    ∫ x : ℝ, prefixTest P c j x = bitDeviation P c (2^j) / (2:ℝ)^j := by
  simp_rw [prefixTest_sum]
  rw [integral_finsetSum,bitDeviation,Finset.sum_div]
  · apply Finset.sum_congr rfl
    intro k _
    rw [prefixCell,integral_indicator_const _ measurableSet_Ico,
      Real.volume_real_Ico_of_le (div_le_div_of_nonneg_right (by linarith) (by positivity)),
      smul_eq_mul]
    ring
  · intro k _
    exact (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const measure_Ico_lt_top.ne)

variable {P : ℕ → Prop} {c : ℝ}

theorem prefixTest_tendsto (hc : c = 0 ∨ c = 1)
    (h : ∀ᵐ x : ℝ, 0 < x → ∀ᶠ j in atTop, orbitBit P (dyadicPrefix x j) = c) :
    Tendsto (fun j : ℕ => bitDeviation P c (2^j) / (2:ℝ)^j) atTop (𝓝 0) := by
  let bound := (Ico (0:ℝ) 1).indicator (fun _ => (1:ℝ))
  have hb : Integrable bound volume :=
    (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const measure_Ico_lt_top.ne)
  have hm (j : ℕ) : AEStronglyMeasurable (prefixTest P c j) volume := by
    have hk : Measurable (orbitBit P) := measurable_of_countable _
    have hd : Measurable fun x => dyadicPrefix x j :=
      (measurable_const.mul measurable_id).nat_floor
    have he : Measurable fun x => |orbitBit P (dyadicPrefix x j) - c| :=
      continuous_abs.measurable.comp ((hk.comp hd).sub measurable_const)
    exact (he.indicator measurableSet_Ico).aestronglyMeasurable
  have hw (j : ℕ) : ∀ᵐ x : ℝ, ‖prefixTest P c j x‖ ≤ bound x := by
    refine Eventually.of_forall fun x => ?_
    unfold prefixTest bound
    by_cases hx : x ∈ Ico (0:ℝ) 1
    · rw [indicator_of_mem hx,indicator_of_mem hx,Real.norm_eq_abs,abs_abs]
      unfold orbitBit
      rcases hc with rfl|rfl <;> split <;> norm_num
    · simp [hx]
  have ht : ∀ᵐ x : ℝ, Tendsto (fun j => prefixTest P c j x) atTop (𝓝 0) := by
    filter_upwards [h,volume.ae_ne (0:ℝ)] with x hx hn
    apply tendsto_const_nhds.congr'
    by_cases hi : x ∈ Ico (0:ℝ) 1
    · filter_upwards [hx (lt_of_le_of_ne hi.1 (Ne.symm hn))] with j hj
      simp [prefixTest,hi,hj]
    · exact Eventually.of_forall fun j => by simp [prefixTest,hi]
  have hh := tendsto_integral_of_dominated_convergence (f := fun _ => (0:ℝ)) bound hm hb hw ht
  simpa only [prefixTest_integral,integral_zero] using hh

end FormalDerivativeCollatz
