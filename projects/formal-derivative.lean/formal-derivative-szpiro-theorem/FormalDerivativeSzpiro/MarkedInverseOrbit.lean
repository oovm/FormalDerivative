import FormalDerivativeSzpiro.MarkedInverseDrop
import FormalDerivativeSzpiro.MarkedPowerCriterion
import FormalDerivativeElementary.InvolutionQuotient

/-! The absolute size of the repeated moving layers cannot be made
sublinear. Every CM field contains a single orbit of powers on which
the two-sided radical stays fixed and the repeated part has slope two. -/

namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height FormalDerivativeElementary Filter
open scoped Classical WithZero
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K : Type*} [Field K] [NumberField K]

theorem chartRad_pos_power (x : K) {n : ℕ} (hn : 0 < n) :
    chartRad (x^n) = chartRad x := by
  refine finsum_congr fun P => ?_
  have he : 1 < (P.valuation K x)^n ↔ 1 < P.valuation K x := by
    exact ⟨fun h => lt_of_not_ge fun hl => h.not_ge (pow_le_one₀ zero_le hl),
      fun h => one_lt_pow₀ h hn.ne'⟩
  simp only [firstLayer,map_pow,he]

variable [IsCMField K]

theorem cm_inverse_base (K : Type*) [Field K] [NumberField K] [IsCMField K] :
    ∃ x : K, x ≠ 0 ∧ IsCMField.complexConj K x = x⁻¹ ∧ 0 < logHeight₁ x := by
  obtain ⟨a,ha⟩ : ∃ a : K, a ≠ IsCMField.complexConj K a := by
    by_contra! h
    apply IsCMField.complexConj_ne_one K
    ext a
    exact (h a).symm
  exact unbounded_inverse_pairs (IsCMField.complexConj K).toRingEquiv
    (IsCMField.complexConj_apply_apply K) ha 0

theorem cm_inverse_arch {x : K} (hx : x ≠ 0) (hi : IsCMField.complexConj K x = x⁻¹)
    (v : InfinitePlace K) : v x = 1 := by
  have he : v x * v x = 1 := by
    calc
      _ = v x * v (IsCMField.complexConj K x) := by rw [IsCMField.infinitePlace_complexConj]
      _ = 1 := by rw [hi,← map_mul,mul_inv_cancel₀ hx,map_one]
  have hv : 0 < v x := v.val.pos hx
  have hf : (v x - 1) * (v x + 1) = 0 := by nlinarith only [he]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right (by positivity))

theorem cm_inverse_mass {x : K} (hx : x ≠ 0) (hi : IsCMField.complexConj K x = x⁻¹)
    (hh : 0 < logHeight₁ x) :
    x ≠ IsCMField.complexConj K x ∧ x+1 ≠ 0 ∧
    movingRepeat x (IsCMField.complexConj K x) = 2 * logHeight₁ x - traceSupport x := by
  have hn : x ≠ IsCMField.complexConj K x := by
    intro he
    apply positive_height_power_ne_one hh (by decide : 0 < 2)
    rw [sq,show x*x = x*x⁻¹ from congrArg (x*·) (he.trans hi),mul_inv_cancel₀ hx]
  have hs : x+1 ≠ 0 := by
    intro he
    have hm : x = -1 := eq_neg_of_add_eq_zero_left he
    exact hn (by simp [hm])
  have h := inverse_drop_mass hx hs (cm_inverse_arch hx hi)
  rw [movingSupport_inv hx hs] at h
  exact ⟨hn,hs,by rw [hi]; linarith only [h]⟩

theorem cm_inverse_orbit (K : Type*) [Field K] [NumberField K] [IsCMField K] :
    ∃ x : K, 0 < logHeight₁ x ∧ ∀ n : ℕ, 0 < n →
      x^n ≠ 0 ∧ x^n+1 ≠ 0 ∧ x^n ≠ IsCMField.complexConj K (x^n) ∧
      movingSupport (x^n) (IsCMField.complexConj K (x^n)) = traceSupport x ∧
      movingRepeat (x^n) (IsCMField.complexConj K (x^n)) =
        2 * logHeight₁ (x^n) - traceSupport x := by
  obtain ⟨x,hx,hi,hh⟩ := cm_inverse_base K
  refine ⟨x,hh,fun n hn => ?_⟩
  have he : IsCMField.complexConj K (x^n) = (x^n)⁻¹ := by rw [map_pow,hi,inv_pow]
  have hp : 0 < logHeight₁ (x^n) := by rw [logHeight₁_pow]; positivity
  obtain ⟨hne,hs,hm⟩ := cm_inverse_mass (pow_ne_zero n hx) he hp
  have hsupp : traceSupport (x^n) = traceSupport x := by
    rw [traceSupport,traceSupport,← inv_pow,chartRad_pos_power _ hn,chartRad_pos_power _ hn]
  refine ⟨pow_ne_zero n hx,hs,hne,?_,hm.trans (by rw [hsupp])⟩
  rw [he,movingSupport_inv (pow_ne_zero n hx) hs,hsupp]

end FormalDerivative.Szpiro.FieldProfile.Line
