import FormalDerivativeSzpiro.FreyThreshold

/-! The exponent loss disappears only after allowing slack in the slope. -/
namespace FormalDerivative.Szpiro.FreyPowers

theorem exponent_log_bound {d : ℝ} (hd : 0 < d) {n : ℕ} (hn : 0 < n) :
    Real.log (exponentPart n) ≤
      d * Real.log (value n) - Real.log (d * Real.log 5) - 1 := by
  have h5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hi := exponentPart_pos n
  have hj := Nat.le_of_dvd hn (exponentPart_dvd hn)
  have hpow : 5^n ≤ value n := by
    have h := Nat.pow_lt_pow_left (by decide : 5 < 6) hn.ne'
    unfold value
    omega
  have hv : Real.log ((5:ℝ)^n) ≤ Real.log (value n) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hpow)
  rw [Real.log_pow] at hv
  have hu : Real.log (exponentPart n) ≤ Real.log n :=
    Real.log_le_log (by positivity) (by exact_mod_cast hj)
  have hx := Real.log_le_sub_one_of_pos (show 0 < (d * Real.log 5) * (n:ℝ) by positivity)
  rw [Real.log_mul (by positivity) (by positivity)] at hx
  linarith [mul_le_mul_of_nonneg_left hv hd.le]

/-- The threshold concerns only the excess orders of the base. -/
def BaseThreshold : Prop :=
  ∀ d : ℝ, 0 < d → ∃ B : ℝ, ∀ n : ℕ, 0 < n →
    3 * Real.log (baseLoss n) ≤ (1+d) * Real.log (value n) + B

theorem baseThreshold_of_family (h : ∀ L : ℝ, 6 < L → FamilyBound L) :
    BaseThreshold := by
  intro d hd
  have hl : 6 < 6+2*d := by linarith
  obtain ⟨B,hB⟩ := (family_iff_loss hl.le).mp (h _ hl)
  refine ⟨B/2,?_⟩
  intro n hn
  have hi : 0 ≤ Real.log (exponentPart n) :=
    Real.log_nonneg (by exact_mod_cast (exponentPart_pos n : 1 ≤ exponentPart n))
  have hw : 0 ≤ Real.log (baseLoss n) :=
    Real.log_nonneg (by exact_mod_cast (baseLoss_pos n : 1 ≤ baseLoss n))
  have hx := hB n hn
  unfold lossExcess at hx
  linarith [mul_nonneg hd.le hi, mul_nonneg hd.le hw]

theorem family_of_baseThreshold (h : BaseThreshold) (L : ℝ) (hL : 6 < L) :
    FamilyBound L := by
  have h0 : 0 < L := by linarith
  let d := (L-6)/(2*L)
  have hd : 0 < d := div_pos (by linarith) (by positivity)
  have he : 2*L*d = L-6 := mul_div_cancel₀ _ (by positivity : 2*L ≠ 0)
  obtain ⟨B,hB⟩ := h d hd
  apply (family_iff_loss hL.le).mpr
  refine ⟨L*(B/3-Real.log (d*Real.log 5)-1),?_⟩
  intro n hn
  unfold lossExcess
  linarith [mul_le_mul_of_nonneg_left (hB n hn) h0.le,
    mul_le_mul_of_nonneg_left (exponent_log_bound hd hn) h0.le,
    congrArg (fun t : ℝ => t * Real.log (value n)) he]

theorem family_iff_baseThreshold :
    (∀ L : ℝ, 6 < L → FamilyBound L) ↔ BaseThreshold :=
  ⟨baseThreshold_of_family, family_of_baseThreshold⟩

end FormalDerivative.Szpiro.FreyPowers
