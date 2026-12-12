import FormalDerivativeRiemann.DedekindRatioEnergy

/-!
# 同一个尺度和截断下，任意删去一批比例之后仍需有很大的有符号相关和
-/

namespace FormalDerivativeRiemann.Dedekind

open Finset NumberField Complex Filter Topology Asymptotics MeasureTheory
open scoped Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

noncomputable def outsideRatios (S : Finset (ℕ × ℕ)) (t : ℝ) (N : ℕ) : ℝ :=
  ∑ m ∈ range N, ∑ n ∈ (range N).erase m, if matchedRatio S m n then 0 else
    (heatTerm K m t * conj (heatTerm K n t)).re

theorem heatPairs_split_ratios (S : Finset (ℕ × ℕ)) (t : ℝ) (N : ℕ) :
    heatPairs K t N = ratioContribution K S t N + outsideRatios K S t N := by
  unfold heatPairs ratioContribution outsideRatios
  rw [← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  have he : (range N).erase m = (range N).filter (fun n => n ≠ m) := by
    ext x
    simp only [mem_erase, mem_filter, and_comm]
  rw [he, Finset.sum_filter, Finset.sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  by_cases h : n = m <;> by_cases hmn : matchedRatio S m n <;> simp [h,hmn]

theorem ratioContribution_uniform {a b : ℝ} (hb : 1/2 < b) (hb1 : b ≤ 1) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t : ℝ, 0 < t → ∀ N : ℕ, ∀ S : Finset (ℕ × ℕ),
      (#S : ℝ) ≤ (t ^ (b-a))^2 → |ratioContribution K S t N| ≤ D * (t ^ (-a))^2 := by
  obtain ⟨D,hD,h⟩ := heatDiagonal_bound K hb hb1
  refine ⟨D,hD,fun t ht N S hS => ?_⟩
  have hs := heatTerm_summable K ht
  have hsq : Summable (fun n => ‖heatTerm K n t‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_)
      (hs.norm.mul_right (∑' n, ‖heatTerm K n t‖))
    rw [sq]
    exact mul_le_mul_of_nonneg_left (hs.norm.le_tsum n (fun _ _ => norm_nonneg _)) (norm_nonneg _)
  have hsum := (hsq.sum_le_tsum (range N) (fun _ _ => sq_nonneg _)).trans (h t ht)
  refine (ratioContribution_le K S t N).trans ((mul_le_mul hS hsum
    (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)).trans (le_of_eq ?_))
  rw [mul_left_comm, ← mul_pow, ← Real.rpow_add ht, show b - a + -b = -a by ring]

theorem outsideRatios_exceeds {ρ : ℂ} (hz : continuedZeta K ρ = 0) (hlt : ρ.re < 1)
    {a b : ℝ} (hb : 1/2 < b) (hba : b ≤ a) (hρ : a < ρ.re)
    (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ t < δ ∧ ∀ᶠ N : ℕ in atTop, ∀ S : Finset (ℕ × ℕ),
      (#S : ℝ) ≤ (t ^ (b-a))^2 → C * (t ^ (-a))^2 < outsideRatios K S t N := by
  obtain ⟨D,_,h⟩ := ratioContribution_uniform K (a := a) hb (hba.trans (hρ.trans hlt).le)
  obtain ⟨t,ht,htδ,hN⟩ := heatPairs_exceeds K hz hlt (hb.trans_le hba) hρ (D+C) hδ
  refine ⟨t,ht,htδ,?_⟩
  filter_upwards [hN] with N hn
  intro S hS
  have hu := (le_abs_self _).trans (h t ht N S hS)
  rw [heatPairs_split_ratios K S, add_mul] at hn
  linarith only [hu,hn]

end FormalDerivativeRiemann.Dedekind
