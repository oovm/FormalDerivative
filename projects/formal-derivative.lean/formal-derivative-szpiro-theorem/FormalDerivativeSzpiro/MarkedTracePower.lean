import FormalDerivativeSzpiro.MarkedTraceCrowding

/-! An iterated square keeps both oriented first layers fixed, while its height escapes every fixed bound. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero
set_option maxHeartbeats 1000000

theorem trace_power_large (M : ℝ) :
    ∃ x : ℚ, 1 < x ∧ M < logHeight₁ x ∧ chartRad x = chartRad (2:ℚ) ∧
      chartRad x⁻¹ = chartRad (2:ℚ)⁻¹ := by
  let f := fun n : ℕ => (2:ℚ)^((2:ℕ)^n)
  have hp (n : ℕ) : 1 < f n := one_lt_pow₀ (by norm_num) (by positivity)
  have he (n : ℕ) : f (n+1) = (f n)^2 := by unfold f; rw [pow_succ (2:ℕ),pow_mul]
  have hi : StrictMono f := strictMono_nat_of_lt_succ fun n => by
    rw [he,sq]
    exact lt_mul_of_one_lt_right (zero_lt_one.trans (hp n)) (hp n)
  have hr (n : ℕ) : chartRad (f n) = chartRad (2:ℚ) ∧
      chartRad (f n)⁻¹ = chartRad (2:ℚ)⁻¹ := by
    induction n with
    | zero => simp [f]
    | succ n ih => rw [he,← inv_pow,chartRad_square,chartRad_square]; exact ih
  have hex : ∃ n, M < logHeight₁ (f n) := by
    by_contra! h
    apply (Set.infinite_range_of_injective hi.injective)
    refine (NumberField.finite_setOfPred_logHeight₁_le ℚ M).subset ?_
    rintro _ ⟨n,rfl⟩
    exact h n
  obtain ⟨n,hn⟩ := hex
  exact ⟨f n,hp n,hn,hr n⟩

theorem trace_power_frame {x : ℚ} (hx : 1 < x) :
    ∃ a b : ℚ, a ≠ 0 ∧ b ≠ 0 ∧ a^2-b^2 = 1 ∧ a+b = x ∧
      logHeight (affine (b^2)) ≤ 4 * logHeight₁ x + 2 * traceCost ℚ + archError ℚ := by
  let a := (x+x⁻¹)*(2:ℚ)⁻¹
  let b := (x-x⁻¹)*(2:ℚ)⁻¹
  have hp := zero_lt_one.trans hx
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := mul_pos (sub_pos.mpr (((inv_lt_one₀ hp).mpr hx).trans hx)) (by norm_num)
  refine ⟨a,b,ha.ne',hb.ne',?_,?_,?_⟩
  · unfold a b
    field_simp
    ring
  · unfold a b
    ring
  · have hm := logHeight₁_mul_le (x-x⁻¹) (2:ℚ)⁻¹
    have hs := logHeight₁_sub_le x x⁻¹
    rw [logHeight₁_inv] at hm hs
    have hh := affine_height (pow_ne_zero 2 hb.ne')
    rw [logHeight₁_pow] at hh
    push_cast at hh
    unfold traceCost
    unfold b at hh ⊢
    linarith only [hm,hs,hh]

end FormalDerivative.Szpiro.FieldProfile.Line
