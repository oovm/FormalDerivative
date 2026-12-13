import FormalDerivativeSzpiro.MarkedChartRepeat

/-! A single exceptional point must spend excess in all three charts.
The joint bound keeps the cost of the first layer only once. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero

variable {K : Type*} [Field K] [NumberField K] {δ B : ℝ} {S : Set K} {z : K}

theorem bad_chart_gap (h : badPoint δ B S z) :
    (∀ i, δ * markedHeight z + B - archError K < repeatMass (chart (-z) i)) ∧
    (2+δ) * markedHeight z + B - 3 * archError K <
      ∑ i, repeatMass (chart (-z) i) := by
  have ht := neg_ne_zero.mpr h.2.1
  have hs : -z+1 ≠ 0 := by rw [add_comm,← sub_eq_add_neg]; exact sub_ne_zero.mpr h.2.2.1.symm
  have hr := chartRad_sum ht hs
  rw [neg_neg] at hr
  have hb : joint z + B < (1-δ) * markedHeight z := by
    have hg := h.2.2.2
    unfold frameExcess at hg
    unfold markedHeight
    linarith only [hg,(frame_loss_window ht hs).2]
  have hlow (i : Fin 3) : markedHeight z - archError K - chartRad (chart (-z) i) ≤
      repeatMass (chart (-z) i) := by
    rw [repeat_eq (regular ht hs i).1]
    exact sub_le_sub (chart_height_lower ht hs i) le_rfl
  constructor
  · intro i
    have hle : chartRad (chart (-z) i) ≤ joint z := by
      rw [← hr]
      exact Finset.single_le_sum (f := fun j => chartRad (chart (-z) j))
        (fun j _ => chartRad_nonneg _) (Finset.mem_univ i)
    linarith only [hb,hle,hlow i]
  · rw [Fin.sum_univ_three] at hr ⊢
    linarith only [hb,hr,hlow 0,hlow 1,hlow 2]

theorem switch_of_one_chart (δ C : ℝ) (hd : 0 ≤ δ)
    (h : ∀ z : K, z ≠ 0 → z ≠ 1 →
      ∃ i, repeatMass (chart (-z) i) ≤ δ * markedHeight z + C) :
    SwitchBound K δ := by
  by_contra hf
  obtain ⟨z,hz,_⟩ := bad_above hd hf Set.finite_empty (C + archError K) 0
  obtain ⟨i,hi⟩ := h z hz.2.1 hz.2.2.1
  linarith only [(bad_chart_gap hz).1 i,hi]

end FormalDerivative.Szpiro.FieldProfile.Line
