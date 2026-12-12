import FormalDerivativeRiemann.DedekindMangoldtBound

/-!
# 形式对数导数的加权除数和：大除数统一缩小，小除数总量有界
-/

namespace FormalDerivativeRiemann.Dedekind

open Finset ArithmeticFunction NumberField Complex Filter Topology Asymptotics MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem mangoldt_divisor_weight {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, ∀ n : ℕ, (∑ d ∈ n.divisors, ‖normMangoldt K d‖ / (d : ℝ)^ε) ≤
      B + Real.log n / 2 := by
  let D : ℝ := Module.finrank ℚ K
  have htop : Tendsto (fun d : ℕ => (d : ℝ)^ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  obtain ⟨M,hM⟩ := eventually_atTop.1 (htop.eventually (eventually_gt_atTop (2 * D)))
  let w (d : ℕ) := ‖normMangoldt K d‖ / (d : ℝ)^ε
  have hw (d : ℕ) : 0 ≤ w d := by unfold w; positivity
  refine ⟨∑ d ∈ range M, w d, fun n => ?_⟩
  have hlarge (d : ℕ) (hd : M ≤ d) : w d ≤ vonMangoldt d / 2 := by
    have h := hM d hd
    have hD : 0 ≤ D := Nat.cast_nonneg _
    have hp : 0 < (d : ℝ)^ε := by linarith
    apply (div_le_iff₀ hp).mpr
    apply (normMangoldt_le_vonMangoldt K d).trans
    change D * vonMangoldt d ≤ _
    nlinarith [mul_le_mul_of_nonneg_right h.le (vonMangoldt_nonneg (n := d))]
  have hsmall : (∑ d ∈ n.divisors.filter (fun d => d < M), w d) ≤ ∑ d ∈ range M, w d :=
    sum_le_sum_of_subset_of_nonneg (fun d hd => mem_range.mpr (mem_filter.mp hd).2)
      (fun d _ _ => hw d)
  rw [← sum_filter_add_sum_filter_not _ (fun d => d < M)]
  refine add_le_add hsmall ?_
  rw [← vonMangoldt_sum, Finset.sum_div]
  refine le_trans (sum_le_sum fun d hd => hlarge d (not_lt.mp (mem_filter.mp hd).2)) ?_
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => div_nonneg vonMangoldt_nonneg (by norm_num))

theorem mangoldt_divisor_eventual {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (∑ d ∈ n.divisors, ‖normMangoldt K d‖ / (d : ℝ)^ε) ≤ Real.log n := by
  obtain ⟨B,hB⟩ := mangoldt_divisor_weight K hε
  have htop : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [htop.eventually (eventually_ge_atTop (2*B))] with n hn
  exact (hB n).trans (by linarith)

end FormalDerivativeRiemann.Dedekind
