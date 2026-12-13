import FormalDerivativeSzpiro.MarkedPowerBudget

/-! A failure has a single positive-height witness simultaneous in all
degrees. Conversely a degree may be chosen separately for each input. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height Finset
open scoped Classical WithZero
set_option maxHeartbeats 1200000

variable {K : Type*} [Field K] [NumberField K]

theorem positive_height_power_ne_one {x : K} (hh : 0 < logHeight₁ x)
    {n : ℕ} (hn : 0 < n) : x^n ≠ 1 := by
  intro he
  have hp : 0 < logHeight₁ (x^n) := by rw [logHeight₁_pow]; positivity
  rw [he,logHeight₁_one] at hp
  exact (lt_irrefl _ hp)

theorem simultaneous_power_obstruction {δ : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 1)
    (hf : ¬ SwitchBound K δ) (C : ℝ) :
    ∃ x : K, x ≠ 0 ∧ 0 < logHeight₁ x ∧
      ∀ n : ℕ, 0 < n → x^n ≠ 1 ∧
        joint (x^n) + C + repeatMass (powerSum x n)⁻¹ <
          (1-δ/(n:ℝ)) * logHeight₁ (x^n) + totalWeight K * Real.log n := by
  have hex : ∃ x : K, x ≠ 0 ∧ x ≠ 1 ∧ joint x + max C 0 < (1-δ)*logHeight₁ x := by
    by_contra! hb
    apply hf
    exact switch_outside_finite hd hu (Set.finite_empty : (∅ : Set K).Finite)
      (B := max C 0) (fun x _ hx h1 => hb x hx h1)
  obtain ⟨x,hx,_,hb⟩ := hex
  have hj : 0 ≤ joint x := by
    apply finsum_nonneg
    intro P
    split
    · exact le_rfl
    · exact weight_nonneg P
  have hh : 0 < logHeight₁ x := by
    by_contra! h
    exact hb.not_ge ((mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu) h).trans
      (add_nonneg hj (le_max_right _ _)))
  refine ⟨x,hx,hh,?_⟩
  intro n hn
  have h1 := positive_height_power_ne_one hh hn
  refine ⟨h1,?_⟩
  linarith only [hb,le_max_left C 0,power_deficit_transfer hx hn h1 δ]

/-- The logarithmic fee is on the height side of the required estimate.
It cannot be absorbed into a constant when the chosen degree varies freely. -/
def AdaptivePowerBound (K : Type*) [Field K] [NumberField K] (δ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ x : K, x ≠ 0 → 0 < logHeight₁ x → ∃ n : ℕ, 2 ≤ n ∧
    (1-δ/(n:ℝ)) * logHeight₁ (x^n) + totalWeight K * Real.log n ≤
      joint (x^n) + C + repeatMass (powerSum x n)⁻¹

theorem switch_of_adaptive_power {δ : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 1)
    (h : AdaptivePowerBound K δ) : SwitchBound K δ := by
  obtain ⟨C,hC⟩ := h
  by_contra hf
  obtain ⟨x,hx,hh,hbad⟩ := simultaneous_power_obstruction hd hu hf C
  obtain ⟨n,hn,he⟩ := hC x hx hh
  exact (hbad n (by omega)).2.not_ge he

theorem curves_of_adaptive_powers (h : ∀ δ : ℝ, 0 < δ → δ < 1 → AdaptivePowerBound K δ) :
    ∀ L : ℝ, 6 < L → CurveBound K L :=
  curves_of_switch fun δ hd hu => switch_of_adaptive_power hd.le hu.le (h δ hd hu)

theorem curves_of_fixed_powers {n : ℕ} (hn : 2 ≤ n)
    (h : ∀ ε : ℝ, 0 < ε → ε < 1/(n:ℝ) → ∃ C : ℝ, ∀ x : K, x ≠ 0 → x^n ≠ 1 →
      (1-ε) * logHeight₁ (x^n) ≤ joint (x^n) + C) :
    ∀ L : ℝ, 6 < L → CurveBound K L := by
  apply curves_of_adaptive_powers
  intro δ hd hu
  have hp : 0 < n := by omega
  have hp' : 0 < (n:ℝ) := by positivity
  obtain ⟨C,hC⟩ := h (δ/n) (div_pos hd hp') (div_lt_div_of_pos_right hu hp')
  refine ⟨C + totalWeight K * Real.log n,?_⟩
  intro x hx hh
  refine ⟨n,hn,?_⟩
  linarith only [hC x hx (positive_height_power_ne_one hh hp),repeat_nonneg (powerSum x n)⁻¹]

end FormalDerivative.Szpiro.FieldProfile.Line
