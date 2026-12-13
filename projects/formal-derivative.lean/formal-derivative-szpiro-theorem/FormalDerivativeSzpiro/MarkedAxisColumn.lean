import FormalDerivativeSzpiro.MarkedCumulativeHit
import FormalDerivativeSzpiro.MarkedMatrixPrice

/-! The two integral columns are chosen before any place. One local
selector works for both entries; the constant decoding row works for both columns. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero

variable {K : Type*} [Field K] [NumberField K] {w : K} {x y : 𝓞 K}

noncomputable def axisColumn (x y : 𝓞 K) (T : ℕ) (a : Bool) (_ : Unit) : Fin 2 → 𝓞 K :=
  if a then ![y^T, 0] else ![0, x^T]

theorem axis_select (h : boxedPair w x y) (T : ℕ) (v : AbsoluteValue K ℝ) :
    ∃ a, ∀ i, v (axisColumn x y T a () i : K) ≤
      Real.exp (lowerLog ((x:K)^T) ((y:K)^T) v) := by
  unfold lowerLog
  rcases le_total (Real.log (v ((x:K)^T))) (Real.log (v ((y:K)^T))) with hl|hl
  · rw [min_eq_left hl, Real.exp_log (v.pos (pow_ne_zero T h.1))]
    refine ⟨false, fun i => ?_⟩
    fin_cases i <;> simp [axisColumn,v.nonneg]
  · rw [min_eq_right hl, Real.exp_log (v.pos (pow_ne_zero T h.2.1))]
    refine ⟨true, fun i => ?_⟩
    fin_cases i <;> simp [axisColumn,v.nonneg]

theorem axis_normalize (h : boxedPair w x y) (T : ℕ) (a : Bool) :
    ∑ i, (axisColumn x y T a () i : K) * ![((y:K)^T)⁻¹,((x:K)^T)⁻¹] i = 1 := by
  cases a <;> simp [axisColumn,Fin.sum_univ_two,h.1,h.2.1]

theorem axis_height (h : boxedPair w x y) (T : ℕ) :
    logHeight ((fun i => (axisColumn x y T true () i : K)) -
      (fun i => (axisColumn x y T false () i : K))) = T * logHeight₁ (rotate (-w)) := by
  have e : (fun i => (axisColumn x y T true () i : K)) -
      (fun i => (axisColumn x y T false () i : K)) = ![(y:K)^T,-(x:K)^T] := by
    funext i
    fin_cases i <;> simp [axisColumn]
  rw [e, ← logHeight₁_div_eq_logHeight, div_neg, logHeight₁_neg, ← div_pow,
    logHeight₁_pow,h.2.2.1]

theorem axis_cost {δ B : ℝ} {S : Set K} (hw : badPoint δ B S w)
    (h : boxedPair w x y) (T : ℕ) (a : Bool) :
    logHeight ((fun i => (axisColumn x y T a () i : K)) -
      (fun i => (axisColumn x y T false () i : K))) ≤ T * markedHeight w := by
  have price := mul_le_mul_of_nonneg_left (ratio_window hw).2 (Nat.cast_nonneg T : (0:ℝ) ≤ T)
  cases a
  · rw [sub_self,logHeight_zero]
    exact (mul_nonneg (Nat.cast_nonneg _) (zero_le_logHeight₁ _)).trans price
  · rw [axis_height h]
    exact price

end FormalDerivative.Szpiro.FieldProfile.Line
