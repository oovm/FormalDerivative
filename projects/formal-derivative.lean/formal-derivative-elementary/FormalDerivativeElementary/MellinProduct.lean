import Mathlib.Analysis.MellinTransform
import Mathlib.MeasureTheory.Integral.Prod

/-! Multiplicative convolution, with absolute integrability before changing order. -/
namespace FormalDerivativeElementary

open Complex MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 850000

noncomputable def mellinProduct (f g : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ y in Ioi (0 : ℝ), f (y⁻¹ * x) * (g y / (y : ℂ))

theorem measurable_mellinProduct {f g : ℝ → ℂ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (mellinProduct f g) := by
  have h : Measurable (Function.uncurry fun x y : ℝ => f (y⁻¹ * x) * (g y / (y : ℂ))) := by
    unfold Function.uncurry
    fun_prop
  exact h.stronglyMeasurable.integral_prod_right.measurable

theorem hasMellin_product {f g : ℝ → ℂ} {s a b : ℂ} (hf : Measurable f) (hg : Measurable g)
    (ha : HasMellin f s a) (hb : HasMellin g s b) :
    HasMellin (mellinProduct f g) s (a * b) := by
  let F := fun t : ℝ => (t : ℂ) ^ (s-1) * f t
  let G := fun t : ℝ => (t : ℂ) ^ (s-1) * g t
  let H := fun x y : ℝ => G y * ((y : ℂ)⁻¹ * F (y⁻¹ * x))
  have hF : IntegrableOn F (Ioi 0) := ha.1
  have hG : IntegrableOn G (Ioi 0) := hb.1
  have hm : Measurable (Function.uncurry H) := by
    unfold Function.uncurry H F G
    fun_prop
  have hi : Integrable (Function.uncurry H)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with y hy
      have hc := (integrableOn_Ioi_comp_mul_left_iff F 0 (inv_pos.mpr hy)).mpr
        (by simpa using hF)
      exact (hc.const_mul (y : ℂ)⁻¹).const_mul (G y)
    · apply (hG.norm.mul_const (∫ u in Ioi (0 : ℝ), ‖F u‖)).congr
      filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with y hy
      dsimp only [Function.uncurry,H]
      simp_rw [norm_mul, integral_const_mul]
      rw [integral_comp_mul_left_Ioi (fun u => ‖F u‖) 0 (inv_pos.mpr hy), mul_zero,
        inv_inv, smul_eq_mul, norm_inv, Complex.norm_of_nonneg (le_of_lt hy),
        inv_mul_cancel_left₀ (ne_of_gt hy)]
  have inner {x : ℝ} (hx : 0 < x) : (∫ y in Ioi (0 : ℝ), H x y) =
      (x : ℂ) ^ (s-1) • mellinProduct f g x := by
    rw [mellinProduct, smul_eq_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hn := ofReal_ne_zero.mpr (ne_of_gt hy)
    dsimp only [H,F,G]
    rw [ofReal_mul, mul_cpow_ofReal_nonneg (inv_pos.mpr hy).le hx.le, ofReal_inv,
      inv_cpow _ _ (by rw [arg_ofReal_of_nonneg (le_of_lt hy)]; exact Real.pi_pos.ne)]
    have hn' : (y : ℂ) ^ (s-1) ≠ 0 := cpow_ne_zero_iff.mpr (.inl hn)
    field_simp
  constructor
  · exact hi.integral_prod_left.congr
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ hx => inner hx)
  · calc
      mellin (mellinProduct f g) s = ∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ), H x y :=
        setIntegral_congr_fun measurableSet_Ioi fun _ hx => (inner hx).symm
      _ = ∫ y in Ioi (0 : ℝ), ∫ x in Ioi (0 : ℝ), H x y := integral_integral_swap hi
      _ = ∫ y in Ioi (0 : ℝ), G y * a := by
        refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
        dsimp only [H]
        rw [integral_const_mul, integral_const_mul, integral_comp_mul_left_Ioi F 0
          (inv_pos.mpr hy), mul_zero, inv_inv, ← Complex.coe_smul, smul_eq_mul,
          inv_mul_cancel_left₀ (ofReal_ne_zero.mpr (ne_of_gt hy))]
        exact congrArg (G y * ·) ha.2
      _ = a * b := by
        rw [integral_mul_const, mul_comm]
        exact congrArg (a * ·) hb.2

/-- Control one weighted supremum by the same supremum of the first factor
and a single absolute moment of the second. -/
theorem mellinProduct_bound {f g : ℝ → ℂ} (n : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x : ℝ, 0 < x → ‖f x‖ * x^(n+1) ≤ C)
    (hg : MellinConvergent g ((n : ℂ)+1)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, 0 < x → ‖mellinProduct f g x‖ * x^(n+1) ≤ B := by
  let w := fun y : ℝ => ‖(y : ℂ)^n * g y‖
  have hi : IntegrableOn w (Ioi 0) := by
    simp only [MellinConvergent, add_sub_cancel_right, cpow_natCast, smul_eq_mul] at hg
    exact hg.norm
  refine ⟨∫ y in Ioi (0 : ℝ), C * w y,
    integral_nonneg (fun y => mul_nonneg hC (norm_nonneg _)), ?_⟩
  intro x hx
  rw [mellinProduct, ← Complex.norm_of_nonneg (pow_nonneg hx.le (n+1)), ← norm_mul,
    ← integral_mul_const]
  apply norm_integral_le_of_norm_le (hi.const_mul C)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  change 0 < y at hy
  dsimp only [w]
  rw [norm_mul, norm_mul, norm_div, norm_mul, norm_pow, Complex.norm_of_nonneg hy.le,
    Complex.norm_of_nonneg (pow_nonneg hx.le _)]
  have h := mul_le_mul_of_nonneg_right (hf (y⁻¹*x) (mul_pos (inv_pos.mpr hy) hx))
    (mul_nonneg (pow_nonneg hy.le n) (norm_nonneg (g y)))
  apply le_trans _ h
  rw [mul_pow, inv_pow, pow_succ y]
  field_simp
  exact le_rfl

end FormalDerivativeElementary
