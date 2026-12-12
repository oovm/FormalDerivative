import FormalDerivativeRiemann.FloorCountMellin

/-!
# 平衡取整组合的有界性与解析性
-/

namespace FormalDerivativeRiemann.ClassicalZeta

open Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction
open scoped ArithmeticFunction.vonMangoldt
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {ι : Type*} [Fintype ι] {w : ι → ℂ} {b : ι → ℝ}

noncomputable def floorBlend (w : ι → ℂ) (b : ι → ℝ) (x : ℝ) : ℂ :=
  ∑ i, w i * floorCount (b i*x)

theorem floorBlend_small (hb : ∀ i, 0 < b i ∧ b i ≤ 1) {x : ℝ} (hx : x < 1) :
    floorBlend w b x = 0 := by
  apply sum_eq_zero
  intro i _
  have hl := (mul_lt_of_lt_one_right (hb i).1 hx).trans_le (hb i).2
  simp [floorCount, Nat.floor_eq_zero.mpr hl]

theorem floorBlend_bound
    (hb : ∀ i, 0 < b i ∧ b i ≤ 1) (hbal : ∑ i, w i * (b i : ℂ) = 0) (x : ℝ) :
    ‖floorBlend w b x‖ ≤ ∑ i, ‖w i‖ := by
  rcases lt_or_ge x 1 with hx|hx
  · rw [floorBlend_small hb hx, norm_zero]
    exact sum_nonneg fun _ _ => norm_nonneg _
  have he : floorBlend w b x = ∑ i, w i * (floorCount (b i*x) - ((b i*x : ℝ) : ℂ)) := by
    simp only [mul_sub, sum_sub_distrib, ofReal_mul, ← mul_assoc, ← sum_mul, hbal,
      zero_mul, sub_zero, floorBlend]
  rw [he]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  rw [norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  have hi : 0 ≤ b i*x := mul_nonneg (hb i).1.le (by linarith)
  have h : floorCount (b i*x) - ((b i*x : ℝ) : ℂ) =
      (( (⌊b i*x⌋₊ : ℝ) - b i*x : ℝ) : ℂ) := by simp [floorCount]
  rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le hi))]
  linarith [Nat.lt_floor_add_one (b i*x)]

theorem floorBlend_local
    (hb : ∀ i, 0 < b i ∧ b i ≤ 1) (hbal : ∑ i, w i * (b i : ℂ) = 0) :
    LocallyIntegrableOn (floorBlend w b) (Set.Ioi 0) volume := by
  apply (locallyIntegrableOn_const (∑ i, ‖w i‖ : ℝ)).mono
  · apply Measurable.aestronglyMeasurable
    unfold floorBlend floorCount
    fun_prop
  exact Eventually.of_forall fun x => (floorBlend_bound hb hbal x).trans (Real.le_norm_self _)

theorem floorBlend_growth
    (hb : ∀ i, 0 < b i ∧ b i ≤ 1) (hbal : ∑ i, w i * (b i : ℂ) = 0) :
    floorBlend w b =O[atTop] fun t : ℝ => t^(-(0 : ℝ)) := by
  refine IsBigO.of_bound (∑ i, ‖w i‖) (Eventually.of_forall fun t => ?_)
  simpa using floorBlend_bound hb hbal t

theorem floorBlend_convergent
    (hb : ∀ i, 0 < b i ∧ b i ≤ 1) (hbal : ∑ i, w i * (b i : ℂ) = 0) {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (floorBlend w b) (-s) :=
  mellinConvergent_of_isBigO_rpow (a := 0) (b := -s.re-1)
    (floorBlend_local hb hbal) (floorBlend_growth hb hbal) (by rw [neg_re]; linarith)
    (mellin_small_zero (fun _ _ h => floorBlend_small hb h) _) (by rw [neg_re]; linarith)

theorem floorBlend_analytic
    (hb : ∀ i, 0 < b i ∧ b i ≤ 1) (hbal : ∑ i, w i * (b i : ℂ) = 0) :
    AnalyticOnNhd ℂ (fun s : ℂ => s * mellin (floorBlend w b) (-s)) {s | 0 < s.re} := by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const continuous_re)
  intro s hs
  change 0 < s.re at hs
  have hd := mellin_differentiableAt_of_isBigO_rpow (a := 0) (b := -s.re-1) (s := -s)
    (floorBlend_local hb hbal) (floorBlend_growth hb hbal) (by rw [neg_re]; linarith)
    (mellin_small_zero (fun _ _ h => floorBlend_small hb h) _) (by rw [neg_re]; linarith)
  exact (differentiableAt_id.mul (hd.comp s differentiableAt_id.neg)).differentiableWithinAt

end FormalDerivativeRiemann.ClassicalZeta
