import FormalDerivativeSzpiro.MarkedAxisColumn

/-! The two-axis obstruction only needs separated ratio heights.
No radical, marked point, or failure of a height bound occurs here. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero
set_option maxHeartbeats 1200000

variable {K S V : Type*} [Field K] [NumberField K] [Fintype V] {n d m : ℕ}

theorem axis_height_control (ι : S → V) (z : Fin n → V → 𝓞 K)
    {E : ℝ} (he : 0 ≤ E) (hz : ∀ t (v : InfinitePlace K) i, v (z t i : K) ≤ Real.exp E)
    (hn : Fintype.card (MinorSlots V (Fin 2) (d+m+1)) < n)
    (x y : Fin n → 𝓞 K) (hx : ∀ t, (x t : K) ≠ 0) (hy : ∀ t, (y t : K) ≠ 0)
    (T : ℕ) (L : Fin n → ℝ) (hl : ∀ t, 0 ≤ L t)
    (hold : ∀ t j, j < t → T * logHeight₁ ((y j : K)/(x j : K)) +
      jetCharge K (d+m) E ≤ L t)
    (hgap :
      let D := Fintype.card (MinorSlots V (Fin 2) (d+m+1))
      let J := Fintype.card (MinorBlock V Unit (m+1))
      ∀ t, D * L t + |minorOverhead K (D+J)| <
        T * logHeight₁ ((y t : K)/(x t : K)) - jetCharge K (d+m) E) :
    pointPrefixHit ι d m z (fun t => axisColumn (x t) (y t) T) false := by
  let H := fun t => (T:ℝ) * logHeight₁ ((y t : K)/(x t : K))
  let f := fun t => lowerLog ((x t : K)^T) ((y t : K)^T)
  let u := fun t a b i => (axisColumn (x t) (y t) T a b i : K)
  have hH (t : Fin n) (a : Bool) (b : Unit) : logHeight (u t a b - u t false b) ≤ H t := by
    cases a
    · rw [sub_self,logHeight_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (zero_le_logHeight₁ _)
    · have eq : u t true b - u t false b = ![(y t:K)^T,-(x t:K)^T] := by
        funext i
        fin_cases i <;> simp [u,axisColumn]
      rw [eq,← logHeight₁_div_eq_logHeight,div_neg,logHeight₁_neg,← div_pow,logHeight₁_pow]

  have hu (t : Fin n) (b : Unit) (v : AbsoluteValue K ℝ) :
      ∃ a, ∀ i, v (u t a b i) ≤ Real.exp (f t v) := by
    unfold f lowerLog
    rcases le_total (Real.log (v ((x t:K)^T))) (Real.log (v ((y t:K)^T))) with h|h
    · rw [min_eq_left h,Real.exp_log (v.pos (pow_ne_zero T (hx t)))]
      refine ⟨false,fun i => ?_⟩
      fin_cases i <;> simp [u,axisColumn,v.nonneg]
    · rw [min_eq_right h,Real.exp_log (v.pos (pow_ne_zero T (hy t)))]
      refine ⟨true,fun i => ?_⟩
      fin_cases i <;> simp [u,axisColumn,v.nonneg]
  have hc (t : Fin n) : 0 ≤ H t + jetCharge K (d+m) E := by
    have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
    have := zero_le_logHeight₁ ((y t : K)/(x t : K))
    unfold H jetCharge
    positivity
  rcases point_prefix_fork (d := d) (m := m) ι z (fun t => axisColumn (x t) (y t) T)
    false with ⟨P,hP⟩|hit
  · exfalso
    have gain (t : Fin n) : H t ≤ -placeSum (f t) := by
      unfold H f
      rw [(lower_power (hx t) (hy t) T).2,neg_mul,neg_neg]
    obtain ⟨hzero,hs⟩ := prefix_cumulative (f := f) (E := fun _ => E) hP (fun _ => he)
      hz hH hold hl hc (fun t => (lower_power (hx t) (hy t) T).1) hu H gain
    apply hn.not_ge
    refine le_trans ?_ hs
    refine le_trans (show n ≤ ∑ _ : Fin n, (1:ℕ) by simp) ?_
    apply Finset.sum_le_sum
    intro t _
    let D := Fintype.card (MinorSlots V (Fin 2) (d+m+1))
    let J := Fintype.card (MinorBlock V Unit (m+1))
    have : Nonempty ↥(pointIndices V (m+1)) := ⟨⟨0,(point_index_mem _).mpr (by simp)⟩⟩
    have hj : (1:ℝ) ≤ J := by exact_mod_cast (show 1 ≤ J from Fintype.card_pos)
    have h : (D:ℝ) * L t + |minorOverhead K (D+J)| < H t - jetCharge K (d+m) E := hgap t
    have hpos := lt_of_le_of_lt
      (add_nonneg (mul_nonneg (Nat.cast_nonneg D) (hl t)) (abs_nonneg _)) h
    have net : 0 < J * (H t - jetCharge K (d+m) E) - D * L t - minorOverhead K (D+J) := by
      linarith only [h,le_abs_self (minorOverhead K (D+J)),le_mul_of_one_le_left hpos.le hj]
    exact Nat.ceil_pos.mpr (div_pos net (lt_of_le_of_ne (hc t) (fun heq =>
      net.not_ge (hzero t heq.symm))))
  · exact hit

end FormalDerivative.Szpiro.FieldProfile.Line
