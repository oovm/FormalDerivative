import FormalDerivativeSzpiro.MarkedMinimum

/-! Two integral alternatives at a marked point. Clearing denominators
does not change the sum of the local minima. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero

variable {K : Type*} [Field K]

noncomputable def lowerLog (x y : K) (v : AbsoluteValue K ℝ) : ℝ :=
  min (Real.log (v x)) (Real.log (v y))

theorem lower_eq {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (v : AbsoluteValue K ℝ) :
    lowerLog x y v = Real.log (v y) - Real.posLog (v (y/x)) := by
  rw [lowerLog, Real.posLog, map_div₀, Real.log_div (v.pos hy).ne' (v.pos hx).ne']
  rcases le_total (Real.log (v x)) (Real.log (v y)) with h|h
  · rw [min_eq_left h, max_eq_right (sub_nonneg.mpr h)]
    ring
  · rw [min_eq_right h, max_eq_left (sub_nonpos.mpr h), sub_zero]

variable [NumberField K]

theorem lower_power {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (T : ℕ) :
    finiteTerms (lowerLog (x^T) (y^T)) ∧
    placeSum (lowerLog (x^T) (y^T)) = -(T : ℝ) * logHeight₁ (y/x) := by
  have hx' := pow_ne_zero T hx
  have hy' := pow_ne_zero T hy
  have h₁ := principal_terms hy'
  have h₂ := positive_terms (div_ne_zero hy' hx')
  rw [funext (lower_eq hx' hy')]
  refine ⟨h₁.sub h₂, ?_⟩
  rw [sum_sub h₁ h₂, sum_principal hy', sum_positive, ← div_pow, logHeight₁_pow]
  ring

theorem integral_ratio {w : K} (hw : w ≠ 0) :
    ∃ x y : 𝓞 K, (x : K) ≠ 0 ∧ (y : K) ≠ 0 ∧ (y : K) / (x : K) = w := by
  obtain ⟨y,x,_,he⟩ := IsFractionRing.div_surjective (𝓞 K) w
  have hn : (y : K) / (x : K) ≠ 0 := by rwa [he]
  exact ⟨x,y,fun h => hn (by rw [h,div_zero]),fun h => hn (by rw [h,zero_div]),he⟩

/-- The scale T is chosen after the representatives. The radical is
charged T times, so the gain does not rely on discarding it. -/
theorem bad_alternatives {δ B : ℝ} {S : Set K} {z : K} (hz : badPoint δ B S z) :
    ∃ x y : 𝓞 K, (x : K) ≠ 0 ∧ (y : K) ≠ 0 ∧ (y : K) / (x : K) = rotate (-z) ∧
    ∀ T : ℕ, 0 < T → finiteTerms (lowerLog ((x : K)^T) ((y : K)^T)) ∧
      placeSum (lowerLog ((x : K)^T) ((y : K)^T)) + T * (joint z + B) <
        -δ * (T * markedHeight z) := by
  obtain ⟨_,h0,h1,hb⟩ := hz
  have ht := neg_ne_zero.mpr h0
  have hs : -z+1 ≠ 0 := by rw [add_comm, ← sub_eq_add_neg]; exact sub_ne_zero.mpr h1.symm
  obtain ⟨x,y,hx,hy,he⟩ := integral_ratio (rotate_regular ht hs).1
  refine ⟨x,y,hx,hy,he,fun T hT => ⟨(lower_power hx hy T).1,?_⟩⟩
  rw [(lower_power hx hy T).2, he, markedHeight]
  rw [frameExcess, frame_loss_sum ht hs] at hb
  have h := mul_lt_mul_of_pos_left hb (show 0 < (T : ℝ) by exact_mod_cast hT)
  linarith only [h]

end FormalDerivative.Szpiro.FieldProfile.Line
