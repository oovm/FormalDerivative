import FormalDerivativeSzpiro.MarkedSquareChart

/-! A universal small-chart estimate fails below slope one half.
The rational parametrization makes all three chart values squares. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero
set_option maxHeartbeats 1000000

private def leg (a : ℚ) := (a^2-1)/(2*a)

private theorem leg_pos {a : ℚ} (ha : 1 < a) : 0 < leg a := by
  exact div_pos (by nlinarith) (by linarith)

private theorem leg_strict {a b : ℚ} (ha : 1 < a) (hab : a < b) : leg a < leg b := by
  rw [leg,leg,div_lt_div_iff₀ (by linarith) (by linarith)]
  have h := mul_pos (sub_pos.mpr hab) (show 0 < a*b+1 by
    have : 0 < a := by linarith
    have : 0 < b := by linarith
    positivity)
  linarith only [h]

theorem square_family_unbounded (M : ℝ) :
    ∃ t : ℚ, t ≠ 0 ∧ t+1 ≠ 0 ∧ M < logHeight (affine t) ∧
      ∀ i, ∃ a : ℚ, chart t i = a^2 := by
  let r := fun n : ℕ => (n:ℚ)+2
  have hr (n : ℕ) : 1 < r n := by unfold r; linarith [Nat.cast_nonneg (α := ℚ) n]
  let f := fun n => (leg (r n))^2
  have hi : StrictMono f := by
    intro n m h
    have he := leg_strict (hr n) (show r n < r m by
      unfold r
      exact add_lt_add_left (Nat.cast_lt.mpr h) _)
    exact pow_lt_pow_left₀ he (leg_pos (hr n)).le (by decide : 2 ≠ 0)
  have hex : ∃ n, M < logHeight₁ (f n) := by
    by_contra! h
    apply (Set.infinite_range_of_injective hi.injective)
    refine (NumberField.finite_setOfPred_logHeight₁_le ℚ M).subset ?_
    rintro _ ⟨n,rfl⟩
    exact h n
  obtain ⟨n,hn⟩ := hex
  have hp : 0 < f n := pow_pos (leg_pos (hr n)) _
  have hs : f n + 1 ≠ 0 := by linarith
  have ht := hp.ne'
  have hh := parameter_le ht hs
  rw [← logHeight_smul_eq_logHeight (jac (f n)) (mul_ne_zero ht hs),← scale_jac ht hs] at hh
  refine ⟨f n,ht,hs,hn.trans_le hh,?_⟩
  let b := ((r n)^2+1)/(2*r n)
  have he : f n+1 = b^2 := by
    have h : r n ≠ 0 := (zero_lt_one.trans (hr n)).ne'
    unfold f leg b
    field_simp
    ring
  intro i
  fin_cases i
  · exact ⟨b,he⟩
  · refine ⟨(leg (r n))⁻¹,?_⟩
    change ((leg (r n))^2)⁻¹ = _
    rw [inv_pow]
  · refine ⟨leg (r n)/b,?_⟩
    change f n/(f n+1) = _
    rw [he]
    exact (div_pow (leg (r n)) b 2).symm

theorem all_charts_exceed {δ : ℝ} (hd : δ < 1/2) (C M : ℝ) :
    ∃ z : ℚ, z ≠ 0 ∧ z ≠ 1 ∧ M < markedHeight z ∧
      ∀ i, δ * markedHeight z + C < repeatMass (chart (-z) i) := by
  obtain ⟨t,ht,hs,hh,hq⟩ := square_family_unbounded
    (max M ((2*C + archError ℚ)/(1-2*δ)))
  obtain ⟨hm,hg⟩ := max_lt_iff.mp hh
  have hu := (div_lt_iff₀ (by linarith : 0 < 1-2*δ)).mp hg
  refine ⟨-t,neg_ne_zero.mpr ht,fun he => hs (by rw [← he,add_neg_cancel]),?_,?_⟩
  · simpa only [markedHeight,neg_neg] using hm
  · intro i
    rw [markedHeight,neg_neg]
    linarith only [hu,square_charts_lower ht hs hq i]

end FormalDerivative.Szpiro.FieldProfile.Line
