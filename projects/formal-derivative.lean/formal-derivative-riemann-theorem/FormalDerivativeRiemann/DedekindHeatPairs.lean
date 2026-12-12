import FormalDerivativeRiemann.DedekindHeatDiagonal

/-!
# 不同范数之间的有限相关和：同一尺度、同一截断
-/

namespace FormalDerivativeRiemann.Dedekind

open Finset NumberField Complex Filter Topology Asymptotics MeasureTheory
open scoped ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

noncomputable def heatPairs (t : ℝ) (N : ℕ) : ℝ :=
  ∑ m ∈ range N, ∑ n ∈ (range N).erase m,
    (heatTerm K m t * conj (heatTerm K n t)).re

theorem heatPairs_eq (t : ℝ) (N : ℕ) :
    heatPairs K t N = ‖∑ n ∈ range N, heatTerm K n t‖ ^ 2 -
      ∑ n ∈ range N, ‖heatTerm K n t‖ ^ 2 := by
  rw [eq_sub_iff_add_eq, heatPairs, ← Finset.sum_add_distrib]
  have hd (z : ℂ) : (z * conj z).re = ‖z‖ ^ 2 := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [← hd, map_sum, Finset.sum_mul, Complex.re_sum]
  refine sum_congr rfl fun m hm => ?_
  rw [Finset.mul_sum, Complex.re_sum, ← hd (heatTerm K m t)]
  exact Finset.sum_erase_add _ _ hm

theorem heatPairs_tendsto {t : ℝ} (ht : 0 < t) :
    Tendsto (heatPairs K t) atTop (𝓝 (heatCross K t)) := by
  have hs := heatTerm_summable K ht
  have hsq : Summable (fun n => ‖heatTerm K n t‖ ^ 2) := by
    have h := hs.norm
    refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_)
      (h.mul_right (∑' n, ‖heatTerm K n t‖))
    rw [sq]
    exact mul_le_mul_of_nonneg_left (h.le_tsum n (fun _ _ => norm_nonneg _)) (norm_nonneg _)
  rw [funext (heatPairs_eq K t)]
  exact (hs.hasSum.tendsto_sum_nat.norm.pow 2).sub hsq.hasSum.tendsto_sum_nat

theorem heatPairs_exceeds {ρ : ℂ} (hz : continuedZeta K ρ = 0) (hlt : ρ.re < 1)
    {a : ℝ} (ha : 1/2 < a) (hρ : a < ρ.re) (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ t < δ ∧ ∀ᶠ N : ℕ in atTop,
      C * (t ^ (-a)) ^ 2 < heatPairs K t N := by
  obtain ⟨t,ht,hδ',h⟩ := heatCross_exceeds K hz hlt ha hρ C hδ
  exact ⟨t,ht,hδ',(heatPairs_tendsto K ht).eventually (lt_mem_nhds h)⟩

end FormalDerivativeRiemann.Dedekind
