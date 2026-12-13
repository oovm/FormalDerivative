import FormalDerivativeSzpiro.MarkedPowerExactCost

/-! Allowing the exponent to depend on the point does not change the
margin in the switch bound. A single square suffices in the reverse direction. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height Finset
open scoped Classical WithZero
set_option maxHeartbeats 1200000

variable {K : Type*} [Field K] [NumberField K]

theorem joint_of_switch_at {δ : ℝ} (hu : δ ≤ 1) (h : SwitchBound K δ) :
    ∃ B : ℝ, ∀ x : K, x ≠ 0 → x ≠ 1 → (1-δ) * logHeight₁ x ≤ joint x + B := by
  obtain ⟨B,hB⟩ := h
  refine ⟨B,?_⟩
  intro x hx h1
  have ht := neg_ne_zero.mpr hx
  have hs : -x+1 ≠ 0 := by rw [add_comm,← sub_eq_add_neg]; exact sub_ne_zero.mpr h1.symm
  obtain ⟨r,s,he⟩ := (score_joint ht hs).1
  have hb := hB (-x) ht hs r s
  rw [he,neg_neg,← logHeight_smul_eq_logHeight (jac (-x)) (mul_ne_zero ht hs),← scale_jac ht hs] at hb
  have hl := chart_height_upper (-x) 1
  change logHeight₁ (-x)⁻¹ ≤ _ at hl
  rw [logHeight₁_inv,logHeight₁_neg] at hl
  linarith only [hb,mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hu)]

theorem power_cost_window {x : K} {n : ℕ} (hx : x ≠ 0) (hn : 0 < n) (h1 : x^n ≠ 1)
    (δ : ℝ) :
    let D := (1-δ)*logHeight₁ x - joint x
    let E := (1-δ/(n:ℝ))*logHeight₁ (x^n) + totalWeight K * Real.log n -
      (joint (x^n) + repeatMass (powerSum x n)⁻¹)
    D ≤ E ∧ E ≤ D + 2*(totalWeight K * Real.log n) + 2*(totalWeight K * Real.log 2) := by
  dsimp only
  constructor
  · linarith only [power_deficit_transfer hx hn h1 δ]
  · have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [logHeight₁_pow,← mul_assoc,sub_mul 1 (δ/(n:ℝ)) (n:ℝ),one_mul,div_mul_cancel₀ _ hn']
    linarith only [power_reverse_budget hx hn h1]

theorem adaptive_power_iff_switch {δ : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 1) :
    AdaptivePowerBound K δ ↔ SwitchBound K δ := by
  refine ⟨switch_of_adaptive_power hd hu,?_⟩
  intro h
  obtain ⟨B,hB⟩ := joint_of_switch_at hu h
  refine ⟨B + 4*(totalWeight K * Real.log 2),?_⟩
  intro x hx hh
  have h1 := positive_height_power_ne_one hh (by decide : 0 < 2)
  have he := (power_cost_window hx (by decide : 0 < 2) h1 δ).2
  have hb := hB x hx (fun e => h1 (by rw [e,one_pow]))
  refine ⟨2,le_rfl,?_⟩
  push_cast at he ⊢
  linarith only [he,hb]

end FormalDerivative.Szpiro.FieldProfile.Line
