import FormalDerivativeSzpiro.MarkedAxisPrefix

/-! Fix the node table first. A failure of the switch bound supplies a
single sequence whose prefixes exhaust the rank budget for every power. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero
set_option maxHeartbeats 1200000

variable {K S V : Type*} [Field K] [NumberField K] [Fintype V] {n d m : ℕ}

theorem axis_batch (ι : S → V) {δ : ℝ} (hd : 0 < δ) (hf : ¬ SwitchBound K δ)
    (z : Fin n → V → 𝓞 K) {E : ℝ} (he : 0 ≤ E)
    (hz : ∀ t (v : InfinitePlace K) i, v (z t i : K) ≤ Real.exp E)
    (hn : Fintype.card (MinorSlots V (Fin 2) (d+m+1)) < n) :
    ∃ (w : ℕ → K) (x y : ℕ → 𝓞 K), Function.Injective w ∧
      (∀ i, boxedPair (w i) (x i) (y i)) ∧
      ∀ T : ℕ, 0 < T → Function.Injective (fun i => poweredRatio T (w i)) ∧
        pointPrefixHit ι d m z (fun t => axisColumn (x t.val) (y t.val) T) false := by
  let D := Fintype.card (MinorSlots V (Fin 2) (d+m+1))
  let J := Fintype.card (MinorBlock V Unit (m+1))
  let Q := jetCharge K (d+m) E
  let R := minorOverhead K (D+J)
  let B := ((D:ℝ)+1)*Q + |R| + 1
  have hq : 0 ≤ Q := by
    have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
    unfold Q jetCharge
    positivity
  have hb : 0 ≤ B := by unfold B; positivity
  obtain ⟨w,x,y,hi,hw,hs,hr⟩ :=
    boxed_list hd.le hf (Set.finite_empty) B 0 (((D:ℝ)+1)/δ)
  refine ⟨w,x,y,hi,fun i => (hw i).2.2,fun T hT => ⟨hr T hT,?_⟩⟩
  let u := fun t : Fin n => δ * ((T:ℝ) * markedHeight (w t.val)) / ((D:ℝ)+1)
  have hu (t : Fin n) : 0 ≤ u t := by
    have := (hw t.val).2.1
    unfold u
    positivity
  have eq (t : Fin n) : ((D:ℝ)+1) * u t = δ * (T * markedHeight (w t.val)) :=
    mul_div_cancel₀ _ (by positivity)
  have hl (t j : Fin n) (h : j < t) : (T:ℝ) * markedHeight (w j.val) + Q ≤ u t + Q := by
    apply add_le_add_left
    have g := hs j.val t.val h
    rw [div_mul_eq_mul_div] at g
    apply (le_div_iff₀ (by positivity : 0 < (D:ℝ)+1)).mpr
    have le := mul_le_mul_of_nonneg_left ((div_lt_iff₀ hd).mp g).le (Nat.cast_nonneg T : (0:ℝ) ≤ T)
    linarith only [le]
  apply axis_prefix_hit (w := fun t => w t.val) (x := fun t => x t.val)
    (y := fun t => y t.val) ι hT (fun t => (hw t.val).1) (fun t => (hw t.val).2.2)
      z he hz hn (fun t => u t + Q) (fun t => add_nonneg (hu t) hq) hl
  intro _ _ t
  have : Nonempty ↥(pointIndices V (m+1)) :=
    ⟨⟨0,(point_index_mem _).mpr (by simp)⟩⟩
  have hj : (1:ℝ) ≤ J := by
    exact_mod_cast (show 1 ≤ J from Fintype.card_pos)
  have tb := le_mul_of_one_le_left hb (show (1:ℝ) ≤ T by exact_mod_cast hT)
  have lo : (D:ℝ) * (u t + Q) + |R| <
      T * B + δ * (T * markedHeight (w t.val)) - Q := by
    have aux : (D:ℝ) * (u t + Q) + |R| <
        B + δ * (T * markedHeight (w t.val)) - Q := by
      unfold B
      linarith only [eq t,hu t]
    linarith only [aux,tb]
  have pos := lt_of_le_of_lt
    (add_nonneg (mul_nonneg (Nat.cast_nonneg D) (add_nonneg (hu t) hq)) (abs_nonneg R)) lo
  exact ((add_le_add_right (le_abs_self R) _).trans_lt lo).trans_le
    (le_mul_of_one_le_left pos.le hj)

end FormalDerivative.Szpiro.FieldProfile.Line
