import FormalDerivativeSzpiro.MarkedPowerOldPlace

/-! A two-sided height comparison after repetition has been charged.
The only lost first layers lie over divisors of the degree. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height Finset
open scoped Classical WithZero
set_option maxHeartbeats 1200000

variable {K : Type*} [Field K] [NumberField K]

noncomputable def powerOldSupport (x : K) (n : ℕ) : ℝ :=
  ∑ᶠ P : Place K, powerOldFee P x n

theorem powerOldFee_terms (x : K) {n : ℕ} (hn : 0 < n) :
    Function.HasFiniteSupport (fun P : Place K => powerOldFee P x n) := by
  refine Set.Finite.subset (firstLayer_terms (inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne' :
    (n:K) ≠ 0))) ?_
  intro P hP
  change powerOldFee P x n ≠ 0 at hP
  unfold powerOldFee at hP
  split at hP
  · exact hP
  · exact (hP rfl).elim

theorem powerOldSupport_le (x : K) {n : ℕ} (hn : 0 < n) :
    powerOldSupport x n ≤ totalWeight K * Real.log n := by
  have h0 : (n:K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hr : powerOldSupport x n ≤ chartRad (n:K)⁻¹ := by
    apply finsum_le_finsum (powerOldFee_terms x hn) (firstLayer_terms (inv_ne_zero h0))
    intro P
    change powerOldFee P x n ≤ firstLayer P (n:K)⁻¹
    unfold powerOldFee
    split
    · exact le_rfl
    · unfold firstLayer
      split
      · exact weight_nonneg P
      · exact le_rfl
  have hh := FormalDerivativeElementary.geom_logHeight (1:K) hn
  simp only [one_pow,sum_const,card_range,nsmul_eq_mul,mul_one,logHeight₁_one,mul_zero,add_zero] at hh
  have h := repeat_nonneg (n:K)⁻¹
  rw [repeat_eq (inv_ne_zero h0),logHeight₁_inv] at h
  linarith only [hr,hh,h]

theorem power_exact_cost {x : K} {n : ℕ} (hx : x ≠ 0) (hn : 0 < n) (h1 : x^n ≠ 1) :
    joint (x^n) + repeatMass (powerSum x n)⁻¹ + powerOldSupport x n =
      joint x + logHeight₁ (powerSum x n) := by
  have hr : chartRad (powerSum x n)⁻¹ = powerNewSupport x n + powerOldSupport x n := by
    unfold chartRad powerNewSupport powerOldSupport
    rw [← finsum_add_distrib (powerNewFee_terms h1) (powerOldFee_terms x hn)]
    exact finsum_congr fun P => powerSum_first_split P hn h1
  rw [joint_power_eq hx hn h1,repeat_eq (inv_ne_zero (powerSum_ne_zero h1)),logHeight₁_inv,hr]
  ring

theorem powerSum_height_lower (x : K) (n : ℕ) :
    ((n:ℝ)-1)*logHeight₁ x ≤ logHeight₁ (powerSum x n) + 2*(totalWeight K * Real.log 2) := by
  have ha := logHeight₁_sub_le (1:K) x
  have hb := logHeight₁_sub_le (1:K) (1-x^n)
  have hc := logHeight₁_mul_le (1-x) (powerSum x n)
  rw [logHeight₁_one] at ha
  rw [sub_sub_cancel,logHeight₁_pow,logHeight₁_one] at hb
  rw [← powerSum_factor] at hc
  linarith only [ha,hb,hc]

theorem power_reverse_budget {x : K} {n : ℕ} (hx : x ≠ 0) (hn : 0 < n) (h1 : x^n ≠ 1) :
    joint x + ((n:ℝ)-1)*logHeight₁ x ≤
      joint (x^n) + repeatMass (powerSum x n)⁻¹ +
      totalWeight K * Real.log n + 2*(totalWeight K * Real.log 2) := by
  linarith only [power_exact_cost hx hn h1,powerOldSupport_le x hn,powerSum_height_lower x n]

end FormalDerivative.Szpiro.FieldProfile.Line
