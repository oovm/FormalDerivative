import FormalDerivativeRiemann.DedekindArchProfile

/-! Uniform bounds on the entire positive scale, valid before summing over ideals. -/
namespace FormalDerivativeRiemann.Dedekind

open NumberField NumberField.InfinitePlace Complex FormalDerivativeElementary
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 950000

private def controls (f : ℝ → ℂ) (n : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → ‖f x‖ * x^(n+1) ≤ C

private theorem exponential_controls (n : ℕ) (u : ℝ → ℝ)
    (hu : ∀ x : ℝ, 0 < x → 0 ≤ u x)
    (hl : ∀ x : ℝ, 1 ≤ x → x ≤ u x) :
    controls (fun x => 2 * (Real.exp (-(u x)) : ℂ)) n := by
  refine ⟨2 * ((n+1).factorial : ℝ), by positivity, ?_⟩
  intro x hx
  rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), Real.exp_neg, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [inv_mul_le_iff₀ (Real.exp_pos _)]
  rcases le_total x 1 with h | h
  · have h1 : (1 : ℝ) ≤ (n+1).factorial := by exact_mod_cast Nat.factorial_pos (n+1)
    exact (pow_le_one₀ hx.le h).trans
      (one_le_mul_of_one_le_of_one_le (Real.one_le_exp_iff.mpr (hu x hx)) h1)
  · exact (pow_le_pow_left₀ hx.le (hl x h) (n+1)).trans
      ((div_le_iff₀ (by positivity : (0 : ℝ) < (n+1).factorial)).mp
        (Real.pow_div_factorial_le_exp (u x) (hu x hx) (n+1)))

private theorem real_controls (n : ℕ) : controls realPlaceProfile n := by
  apply exponential_controls n (fun x => π * x ^ (2 : ℝ))
  · intro x hx; positivity
  · intro x hx
    rw [Real.rpow_two]
    nlinarith [Real.pi_gt_three, mul_nonneg (show 0 ≤ π - 1 by linarith [Real.pi_gt_three])
      (sq_nonneg x)]

private theorem complex_controls (n : ℕ) : controls complexPlaceProfile n := by
  apply exponential_controls n (fun x => 2 * π * x)
  · intro x hx; positivity
  · intro x hx
    exact le_mul_of_one_le_left (by linarith) (by linarith [Real.pi_gt_three])

private theorem iterate_controls {f g : ℝ → ℂ} {n : ℕ}
    (hf : controls f n) (hg : controls g n) (mf : Measurable f) (mg : Measurable g)
    (hf' : MellinConvergent f ((n : ℂ)+1)) (hg' : MellinConvergent g ((n : ℂ)+1))
    (k : ℕ) : controls ((mellinProduct f)^[k] g) n ∧
      Measurable ((mellinProduct f)^[k] g) ∧
      MellinConvergent ((mellinProduct f)^[k] g) ((n : ℂ)+1) := by
  induction k with
  | zero => exact ⟨hg, mg, hg'⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨C,hC,h⟩ := hf
    exact ⟨mellinProduct_bound n hC h ih.2.2, measurable_mellinProduct mf ih.2.1,
      (hasMellin_product mf ih.2.1 ⟨hf',rfl⟩ ⟨ih.2.2,rfl⟩).1⟩

private theorem signature_controls (r c n : ℕ) : controls (signatureProfile r c) n := by
  have hs : 0 < ((n : ℂ)+1).re := by simp; positivity
  have hr := (realPlaceProfile_mellin hs).1
  have hc := (complexPlaceProfile_mellin hs).1
  have mr := measurable_realPlaceProfile
  have mc := measurable_complexPlaceProfile
  cases r with
  | zero => exact (iterate_controls (complex_controls n) (complex_controls n) mc mc hc hc (c-1)).1
  | succ r =>
    obtain ⟨hb,hm,hi⟩ := iterate_controls (complex_controls n) (real_controls n) mc mr hc hr c
    exact (iterate_controls (real_controls n) hb mr hm hr hi r).1

theorem archProfile_power_bound (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → ‖archProfile K x‖ * x^(n+1) ≤ C := by
  obtain ⟨B,hB,h⟩ := signature_controls (nrRealPlaces K) (nrComplexPlaces K) n
  let d := |(discr K : ℝ)| ^ (-(1:ℝ)/2)
  have hd : 0 < d := Real.rpow_pos_of_pos
    (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K))) _
  refine ⟨B / d^(n+1), by positivity, fun x hx => (le_div_iff₀ (by positivity)).mpr ?_⟩
  rw [mul_assoc, ← mul_pow, mul_comm x d]
  exact h _ (mul_pos hd hx)

end FormalDerivativeRiemann.Dedekind
