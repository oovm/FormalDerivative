import FormalDerivativeCollatz.CoupledFees

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped Topology
noncomputable section

def visits (L : ℕ) (s : Gap) : ℝ := ∑ j ∈ range L, survival j s

theorem visits_drop (L : ℕ) (s : Gap) :
    visits L (left s) + visits L (right s) =
    2*visits L s + 2*(survival L s - survival 0 s) := by
  have h := sum_range_succ' (fun j => survival j s) L
  rw [sum_range_succ] at h
  have hs (j : ℕ) : survival (j+1) s = (survival j (left s) + survival j (right s))/2 := rfl
  simp only [hs,← Finset.sum_div,sum_add_distrib] at h
  unfold visits
  linarith only [h]

/-- A nonnegative majorant of the level. The mean decreases by at least
one on the entire unmerged zero level, including the finite exceptional set. -/
structure Reserve (U : Gap → ℝ) : Prop where
  lower : ∀ s, (s.1:ℝ) ≤ U s
  drop : ∀ s, U (left s) + U (right s) ≤ 2*U s
  zero : ∀ e : ℤ, e ≠ 0 → U (left (0,e)) + U (right (0,e)) + 2 ≤ 2*U (0,e)

private theorem large_zero (e : ℤ) (he : 300000000 < potential (0,e)) :
    potential (left (0,e)) + potential (right (0,e)) + 2 ≤ 2*potential (0,e) := by
  have hw := weight_drift (0,e)
  have h0 : potential (0,e) = weight (0,e) := by simp [potential,curve,delay,cap,joint]
  have aux (s : Gap) (hs : s.1 ≤ 1) : potential s ≤ 2000013 + weight s := by
    obtain ⟨d,f⟩ := s
    change d ≤ 1 at hs
    have hj : (joint d f:ℝ) ≤ 2*d := by exact_mod_cast joint_le d f
    rcases (show d = 0 ∨ d = 1 by omega) with rfl|rfl <;>
      norm_num [potential,curve,delay,cap,scale] <;> push_cast at hj <;> linarith
  have hl := aux (left (0,e)) (by simp [left]; split <;> simp)
  have hr := aux (right (0,e)) (by simp [right]; split <;> simp)
  change _ ≤ 49/25 * weight (0,e) + 4 * scale 0 at hw
  rw [show scale 0 = 1 by norm_num [scale]] at hw
  linarith only [hl,hr,hw,h0,he]

/-- Keep the dependence on the initial separation when constructing a reserve. -/
theorem controlled_reserve : ∃ (U : Gap → ℝ) (B : ℝ), Reserve U ∧ 0 ≤ B ∧
    ∀ s, U s ≤ 13*s.1 + weight s + B := by
  obtain ⟨E,hE⟩ := potential_box 300000000
  have hz := hE (0,0) (by rw [potential_zero]; norm_num)
  let cost := fun s => potential (left s) + potential (right s) + 2
  obtain ⟨u,_,hu⟩ := E.exists_max_image cost ⟨_,hz⟩
  have hpos : 0 ≤ cost u := by
    unfold cost
    linarith only [potential_nonneg (left u),potential_nonneg (right u)]
  have hev : ∀ᶠ L in atTop, ∀ s ∈ E, survival L s < 1/2 :=
    (eventually_all_finset E).mpr (fun s _ =>
      (survival_tendsto_zero s).eventually (gt_mem_nhds (by norm_num)))
  obtain ⟨L,hL⟩ := hev.exists
  let U := fun s => potential s + cost u * visits L s
  have h0 (e : ℤ) (he : e ≠ 0) :
      U (left (0,e)) + U (right (0,e)) + 2 ≤ 2*U (0,e) := by
    have h1 : survival 0 (0,e) = 1 := by simp [survival,he]
    have hv := visits_drop L (0,e)
    rw [h1] at hv
    dsimp [U]
    by_cases hb : potential (0,e) ≤ 300000000
    · have hs := hL _ (hE _ hb)
      have hc := hu _ (hE _ hb)
      change potential _ + potential _ + 2 ≤ cost u at hc
      linarith only [hc,potential_nonneg (0,e),congrArg (cost u * ·) hv,
        mul_le_mul_of_nonneg_left hs.le hpos]
    · linarith only [large_zero e (lt_of_not_ge hb),congrArg (cost u * ·) hv,
        mul_le_mul_of_nonneg_left (survival_bounds L (0,e)).2 hpos]
  refine ⟨U,400000000 + cost u * L,?_,by positivity,?_⟩
  · refine ⟨?_,?_,h0⟩
    · intro s
      have hv : 0 ≤ visits L s := sum_nonneg fun j _ => (survival_bounds j s).1
      dsimp [U]
      linarith only [potential_lower s,weight_nonneg s,mul_nonneg hpos hv]
    · rintro ⟨d,e⟩
      cases d with
      | zero =>
        by_cases he : e = 0
        · subst e
          rw [show left (0,0) = (0,0) by decide,show right (0,0) = (0,0) by decide]
          exact (two_mul _).symm.le
        · linarith only [h0 e he]
      | succ d =>
        have h := survival_antitone (d+1,e) (Nat.zero_le L)
        have hv : visits L (left (d+1,e)) + visits L (right (d+1,e)) ≤ 2*visits L (d+1,e) :=
          by rw [visits_drop]; linarith only [h]
        dsimp [U]
        linarith only [potential_drift_pos (d+1) e (by omega),mul_le_mul_of_nonneg_left hv hpos]
  · intro s
    have hV : visits L s ≤ (L:ℝ) := by
      have h := sum_le_sum (s := range L) (f := fun j => survival j s) (g := fun _ => (1:ℝ))
        (fun j _ => (survival_bounds j s).2)
      simpa [visits] using h
    have hs : scale s.1 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hj : (joint s.1 s.2:ℝ) ≤ 2*s.1 := by exact_mod_cast joint_le _ _
    have hc : 0 ≤ cap s.1 := by unfold cap; positivity
    dsimp [U,potential,curve,delay]
    linarith only [hc,hj,mul_le_mul_of_nonneg_left hV hpos,
      mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (joint s.1 s.2) : (0:ℝ) ≤ _)]

theorem reserve_exists : ∃ U : Gap → ℝ, Reserve U := by
  obtain ⟨U,_,hu,_⟩ := controlled_reserve
  exact ⟨U,hu⟩

end

end FormalDerivativeCollatz.Coupling
